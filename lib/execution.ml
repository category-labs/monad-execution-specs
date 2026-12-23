(** The Monad block transition function (YP (2)). *)

open Chain.Ethereum
open Numeric
open Byte_string
open Lens.Infix
open State

(** Validation failure errors. These represent abnormal termination conditions, not expected situations like
    out-of-gas termination. *)
module Error = struct
  type invalid_block =
    | Nonempty_ommers
    | Nonzero_difficulty
    | Nonzero_nonce
    | Wrong_base_fee of {expected : Gas.t}
    | Invalid_gas_limit
    | Gas_above_limit
    | Invalid_timestamp
    | Invalid_number
    | Extra_data_too_long
    | Wrong_parent_hash of {expected : B32.t}
    | Wrong_merkle_root of {kind : [`Transactions | `Withdrawals | `State | `Receipts]; expected : B32.t}
    | Wrong_gas_used of {expected : Gas.t}
    | Wrong_logs_bloom of {expected : Bloom.t}
    | System_transaction_not_first
    | Unknown_system_transaction
    | Duplicate_system_transaction
    | System_transaction_out_of_order
    | Invalid_reward_value
    | Priority_fee_distribution_error
  [@@deriving to_yojson, eq]

  type invalid_system_transaction =
    | Bad_sender of Address.t
    | Bad_transaction_kind of Transaction.kind_tag
    | Missing_recipient
    | Invalid_system_contract of Address.t
    | Non_zero_gas
    | Execution_error
  [@@deriving to_yojson, eq]

  type invalid_transaction =
    | Wrong_chain_id
    | Invalid_signature
    | Invalid_nonce of {addr : Address.t; expected : U64.t}
    | Nonce_overflow
    | Initcode_too_long
    | Insufficient_balance of {balance : U256.t; required : Gas.t}
    | Invalid_delegation of {code : Bytes.t}
    | Cannot_pay_floor_gas of {floor_gas : Gas.t}
    | Cannot_pay_intrinsic_gas of {intrinsic_gas : Gas.t}
    | Empty_authorization_list
    | System_sender_as_authority
    | Transaction_fee_below_base of {base_fee_per_gas : Gas.t}
    | Gas_above_limit
    | System_transaction_error of invalid_system_transaction
  [@@deriving to_yojson, eq]

  type t =
    | Invalid_block of {block : Block.t; reason : invalid_block}
    | Invalid_transaction of {block : Block.t; transaction : Transaction.t; reason : invalid_transaction}
  [@@deriving to_yojson, eq]

  let to_string err = Yojson.Safe.pretty_to_string (to_yojson err)
end

(** Block transition function, parameterized by Monad revision. *)
module Make (Params : sig
  include Chain.Monad.PARAMS
  val trace : bool
end) =
struct
  let invalid_block block reason = Error Error.(Invalid_block {block; reason})
  let invalid_transaction block transaction reason =
    Error Error.(Invalid_transaction {block; transaction; reason})
  type 'a or_error = ('a, Error.t) result

  module VmParams = struct
    include Params
    let debug_tstore = false
  end
  module Instantiation = Host.Instantiate (Params) (Vm.Make (VmParams))
  module Host = Instantiation.Host
  module Vm = Vm.Make (VmParams) (Host)
  module Precompiles = Precompiles.Make (Params)

  (** [prepare_message s g tx w] creates an {!Evmc.Message.t} object corresponding to the transaction [tx]. *)
  let prepare_message (sender : Address.t) (gas : Gas.t) (tx : Transaction.t) (world_state : WorldState.t) =
    let kind, current_target, data, code_address =
      match Transaction.call_or_create tx with
      | Call {to_; data} -> (Evmc.Message.CallKind.Call, to_, data, to_)
      | Create {initcode} -> (Evmc.Message.CallKind.Create, Address.zero, initcode, Address.zero)
    in
    let delegated = Delegation.is_valid_delegation world_state.^(WorldState.account code_address).code in
    Evmc.Message.
      { kind
      ; sender
      ; recipient = current_target
      ; value = Transaction.value tx
      ; gas = Gas.to_int64 gas
      ; code = Bytes.empty (* Pending removal once evmc.ml matches Monad's EVMC. *)
      ; code_address
      ; static = false
      ; delegated
      ; input_data = data
      ; depth = 0l
      ; create2_salt = B32.zeros
      ; memory_capacity = Uint.to_uint32 Vm.Memory.max_memory_usage }

  (** Update the emptying transaction counter of [address] to be equal to
      [current_block_number + Reserve_balance.execution_consensus_delay]. This is done when authorizations
      are processed, to bump the counter of every authority recovered from the authorization list (whether
      valid or not), and after a transaction finishes, to bump the counter of the sender. *)
  let bump_emptying_transaction_counter (address : Address.t) (transaction_state : TransactionState.t) =
    let next_emptying_block =
      Uint.(transaction_state.current_block.header.number + Reserve_balance.execution_consensus_delay)
    in
    let world_state =
      transaction_state.world_state.^(WorldState.next_emptying_transaction_block_for address) <-
        next_emptying_block
    in
    {transaction_state with world_state}

  let append_transaction_receipt
      (block_state : BlockState.t)
      (tx : Transaction.t)
      (result : Evmc.Result.t)
      (transaction_state : TransactionState.t) =
    let receipt =
      (* YP (90) *)
      let logs = List.rev transaction_state.logs in
      (* YP (91) *)
      let succeeded = Evmc.Result.StatusCode.is_success result.status_code in
      let bloom = Bloom.union (Seq.map Log.to_bloom (List.to_seq logs)) in
      Receipt.
        { tx_type = Transaction.kind_tag tx
        ; cumulative_gas_used = (* YP (186) *) block_state.gas_used
        ; bloom
        ; succeeded (* YP (188) *)
        ; logs (* YP (187) *) }
    in
    {block_state with transactions_processed = List.append block_state.transactions_processed [(tx, receipt)]}

  let validate_authorizations (block : Block.t) (tx : Transaction.t) : unit or_error =
    (* Validate transaction list of EIP-7702 SET_CODE transaction. We do not need to check field bounds her
       as these are implicit in the bit widths of the corresponding types. *)
    let open Result in
    match tx with
    | Transaction.SetCode {authorization_list = []; _} ->
        invalid_transaction block tx Empty_authorization_list
    | _ -> return ()

  (** [recover_authorities tx] recovers the authorities of every EIP-7702 authorization in [tx],
      skipping those whose authority cannot be recovered. If any of the recovered authorities is
      equal to the Monad system sender, an error is returned. The processed authorizations are not
      checked for EIP-7702 validity as this does not render the transaction itself invalid. *)
  let recover_authorities (tx : Transaction.t) :
      ((Transaction.Authorization.t * Address.t) list, Error.invalid_transaction) result =
    let open Result in
    List.filter_mapM
      ~f:(fun authorization ->
        match Transaction.Authorization.authority authorization with
        | Some authority when Address.(authority = Chain.Monad.system_sender) ->
            Error Error.System_sender_as_authority
        | Some authority -> Ok (Some (authorization, authority))
        | None -> Ok None )
      (Transaction.authorization_list tx)

  (** [process_authorization s (auth, addr)] checks the EIP-7702 authorization [auth] for validity and
      applies it to [s] if it is valid. This also bumps the emptying transaction counter for the recovered
      authority, even if the authorization is skipped due to a failed validity check.
      [addr] must be the address of the corresponding authority. *)
  let process_authorization
      transaction_state ((authorization, authority) : Transaction.Authorization.t * Address.t) :
      TransactionState.t =
    let open TransactionState in
    (* Bump the emptying transaction counter of the recovered authority. This accounts for auth_condition
       in Monad §6 Algorithm 4.
       Note that, unlike the updates to the authority's code and nonce, this is unconditional and takes
       place even if the authorization is invalid. *)
    let transaction_state = bump_emptying_transaction_counter authority transaction_state in
    (* As per EIP-7702, invalid authorizations are skipped. *)
    if
      (U256.(authorization.chain_id <> zero) && Uint.(U256.to_uint authorization.chain_id <> Params.chain_id))
      || U64.(authorization.nonce = max_t)
    then transaction_state
    else
      let transaction_state =
        { transaction_state with
          accessed_addresses = Address.Set.add authority transaction_state.accessed_addresses }
      in
      let (Account.{code; nonce; _} as authority_account) = transaction_state.^(account authority) in
      if (Bytes.(code = empty) || Delegation.is_valid_delegation code) && U64.(authorization.nonce = nonce)
      then
        let code = Delegation.delegation_code authorization.address in
        let nonce = U64.(authority_account.nonce + one) in
        let authority_account = {authority_account with code; nonce} in
        transaction_state
        |> (fun s -> s.^(account authority) <- authority_account)
        |> fun s ->
        if not (Account.is_empty authority_account) then
          s.^(refund) <- U256.(s.refund + of_uint_exn Gas.tx_authorization_list_refund_per_nonempty)
        else s
      else transaction_state

  let recover_sender (current_block : Block.t) (tx : Transaction.t) : Address.t or_error =
    Result.(
      (* EIP-155. *)
      let$ () =
        match Transaction.chain_id tx with
        | Some chain_id when Uint.(chain_id <> Params.chain_id) ->
            invalid_transaction current_block tx Wrong_chain_id
        | _ -> return ()
      in

      match Transaction.sender Params.chain_id tx with
      | Some sender -> return sender
      | None -> invalid_transaction current_block tx Invalid_signature )

  type transaction_validation = {total_fee : U256.t; effective_gas_price : Uint.t; intrinsic_gas : Gas.t}

  (* Monad-specific transaction validity checks. *)
  let validate_monad_transaction (block : Block.t) (tx : Transaction.t) : unit or_error =
    let open Result in
    match tx with
    | Transaction.SetCode {authorization_list; _} ->
        (* SetCode transactions must not include the Monad system sender in their authorization list. *)
        List.fold_leftM
          ~f:(fun () auth ->
            match Transaction.Authorization.authority auth with
            | Some authority when Address.(authority = Chain.Monad.system_sender) ->
                invalid_transaction block tx System_sender_as_authority
            | _ -> return () )
          () authorization_list
    | _ -> return ()

  (* YP (69) (and related EIPs) *)
  let validate_transaction
      ?(check_gas = true) (block_state : BlockState.t) (tx : Transaction.t) (sender : Address.t) :
      transaction_validation or_error =
    Result.(
      let block = block_state.current_block in

      (* T_g *)
      let tx_gas_limit = Transaction.gas_limit tx in
      (* Tₙ *)
      let tx_nonce = Transaction.nonce tx in

      let sender_account = block_state.^(BlockState.account sender) in
      (* YP (69), check T_g ≤ B_Hl - 𝓁(B_R)ᵤ. *)
      let$ () =
        when_
          Gas.(tx_gas_limit + block_state.gas_used > block.header.gas_limit)
          (invalid_transaction block tx Gas_above_limit)
      in

      (* Basic validity checks. *)
      (* EIP-2681. *)
      let$ () = when_ U64.(tx_nonce = max_t) (invalid_transaction block tx Nonce_overflow) in
      (* YP (71). *)
      let$ () =
        when_
          U64.(sender_account.nonce <> tx_nonce)
          (invalid_transaction block tx (Invalid_nonce {addr = sender; expected = sender_account.nonce}))
      in

      (* EIP-3860. *)
      let$ () =
        (* YP (71) *)
        let initcode_size =
          match Transaction.call_or_create tx with Create {initcode} -> Bytes.length initcode | _ -> 0
        in
        when_
          (initcode_size > Chain.Monad.Constants.max_init_code_size)
          (invalid_transaction block tx Initcode_too_long)
      in

      (* YP (64) *)
      let intrinsic_gas = Gas.tx_intrinsic_gas tx in
      let$ () =
        when_
          (check_gas && Gas.(intrinsic_gas > tx_gas_limit))
          (invalid_transaction block tx (Cannot_pay_intrinsic_gas {intrinsic_gas}))
      in

      (* EIP-7825, adjusted for Monad §3. *)
      let$ () = when_ Gas.(tx_gas_limit > tx_max_gas_limit) (invalid_transaction block tx Gas_above_limit) in

      (* EIP-7623 *)
      let floor_gas = Gas.tx_floor_gas tx in
      let$ () =
        when_
          (check_gas && Gas.(floor_gas > tx_gas_limit))
          (invalid_transaction block tx (Cannot_pay_floor_gas {floor_gas}))
      in

      let header = block.header in
      let$ () =
        when_
          (Bytes.(sender_account.code <> empty) && not (Delegation.is_valid_delegation sender_account.code))
          (invalid_transaction block tx (Invalid_delegation {code = sender_account.code}))
      in
      (* Validate EIP-7702 authorization list if relevant. *)
      let$ () = validate_authorizations block tx in

      (* Calculate effective gas price and max payable gas fee depending on transaction type. *)
      let base_fee_per_gas = header.base_fee_per_gas in
      (* p in YP (66), gas_bid in Monad §2. *)
      let$ effective_gas_price =
        match Gas.tx_effective_gas_price base_fee_per_gas tx with
        | Some effective_gas_price -> Ok effective_gas_price
        | None -> invalid_transaction block tx (Transaction_fee_below_base {base_fee_per_gas})
      in
      let$ () =
        (* Check gas_bid ≥ base_fee as per Monad §2.1. Note that this is equivalent to the check m ≥ H_f
           in YP (69):
             - For legacy and access list transactions, gas_bid = p = Tₚ = m
             - For fee market and set code transactions, gas_bid = p = min(T_f + H_f, Tₘ).
               Since T_f + H_f ≥ H_f, we have min(T_f + H_f, Tₘ) ≥ H_f iff Tₘ = m ≥ H_f.
         *)
        when_
          (check_gas && Gas.(effective_gas_price < base_fee_per_gas))
          (invalid_transaction block tx (Transaction_fee_below_base {base_fee_per_gas}))
      in

      (* Total fee, calculated as T_g × p as in YP (74). As per Monad §2.3, the sender's balance is checked
         against this quantity instead of the up-front cost v₀ described in YP (68). Note that unlike v₀, this
         quantity does not include the value transfer: in Monad a transaction only needs to be able to pay the
         gas fee to considered valid. If the account can pay the gas fees but not the value transfer, the
         transaction will fail but it will not be considered invalid. In particular, irrevocable changes (fees
         paid, nonce incremented) will take place. *)
      let total_fee = Uint.(tx_gas_limit * effective_gas_price) in

      let$ () =
        when_
          Uint.(total_fee > U256.to_uint sender_account.balance)
          (invalid_transaction block tx
             (Insufficient_balance {balance = sender_account.balance; required = total_fee}) )
      in

      let total_fee =
        U256.of_uint_exn Uint.(effective_gas_price * tx_gas_limit)
        (* Cannot fail as the check above ensures total_fee is bounded by balance. *)
      in

      (* Monad-specific validity checks. *)
      let$ () = validate_monad_transaction block tx in

      return {total_fee; effective_gas_price; intrinsic_gas} )

  let validate_monad_system_transaction (block_state : BlockState.t) (tx : Transaction.t) (sender : Address.t)
      : unit or_error =
    let block = block_state.current_block in
    let invalid_system_transaction reason = invalid_transaction block tx (System_transaction_error reason) in
    Result.(
      let$ () =
        (* Sanity check, but note that the only code path that calls this function is under a check that
           sender = system_sender.*)
        when_ Address.(sender <> Chain.Monad.system_sender) (invalid_system_transaction (Bad_sender sender))
      in

      let$ tx_impl =
        match tx with
        | Legacy tx -> return tx
        | _ -> invalid_system_transaction (Bad_transaction_kind (Transaction.kind_tag tx))
      in

      let$ to_ =
        match tx_impl.to_ with Some to_ -> return to_ | None -> invalid_system_transaction Missing_recipient
      in

      let$ () =
        when_
          (not Address.Set.(mem to_ Precompiles.syscall_endpoint_addresses))
          (invalid_system_transaction (Invalid_system_contract to_))
      in

      (* System transactions must have zero gas limit. The transaction validity check skips gas checks.
         The C++ implementation checks against a synthetic gas limit of 2_000_000 instead, so the difference
         could be observable if there are ever system transactions with an intrinsic or floor gas cost above
         that number, which would be considered valid by the spec but rejected by the C++ client. *)
      let$ () =
        when_
          Gas.(tx_impl.gas_limit <> zero || tx_impl.gas_price <> zero)
          (invalid_system_transaction Non_zero_gas)
      in

      (* A Monad system transaction has to satisfy the same validity checks as a regular transaction
         except for gas checks. In particular, the check here will reject a system transaction that comes
         from a sender with non-empty code that isn't a valid delegation. This can only diverge from the
         C++ behavior if the Monad system sender ever has code deployed to it. *)
      let$ _ = validate_transaction ~check_gas:false block_state tx Chain.Monad.system_sender in
      return () )

  (** Process a Monad system transaction. Note that this is different from an Ethereum system message,
      and more closely resembles a regular EOA transaction. In particular:
      1. The sender's nonce is incremented.
      2. The transaction produces logs and a receipt. *)
  let process_monad_system_transaction (block_state : BlockState.t) (tx : Transaction.t) :
      BlockState.t or_error =
    let open Result in
    let sender = Chain.Monad.system_sender in
    let$ () = validate_monad_system_transaction block_state tx sender in

    (* Execute transaction. *)
    let result, transaction_state =
      let transaction_state = TransactionState.make block_state sender tx in

      (* Irrevocable change: increment nonce. YP (73), YP (74), YP (75). *)
      let transaction_state =
        transaction_state.^$(TransactionState.account sender) <-
          (fun sender_account -> {sender_account with nonce = U64.(sender_account.nonce + one)})
      in

      let transaction_state =
        TransactionState.initialize_access_sets tx transaction_state Precompiles.precompile_addresses
      in

      let available_gas = Gas.zero in
      let message = prepare_message sender available_gas tx block_state.world_state in
      Host.call_from_monad_system_transaction message transaction_state
    in
    (* System transactions must succeed. *)
    let$ () =
      when_
        (not (Evmc.Result.StatusCode.is_success result.status_code))
        (invalid_transaction block_state.current_block tx (System_transaction_error Execution_error))
    in

    (* Propagate state changes. *)
    let block_state = {block_state with world_state = transaction_state.world_state} in

    (* Append transaction receipt. *)
    let block_state = append_transaction_receipt block_state tx result transaction_state in

    return block_state

  (* YP (1), YP (61), YP (185) *)
  let process_transaction (block_state : BlockState.t) (tx : Transaction.t) (sender : Address.t) :
      BlockState.t or_error =
    let open Result in
    let header = block_state.current_block.header in
    let$ {total_fee; effective_gas_price; intrinsic_gas} = validate_transaction block_state tx sender in

    let$ legal_authorities =
      match recover_authorities tx with
      | Ok auths -> return auths
      | Error reason -> invalid_transaction block_state.current_block tx reason
    in

    (* Execute transaction. *)
    let result, transaction_state =
      let transaction_state = TransactionState.make block_state sender tx in

      (* Irrevocable change: pay gas fees, increment nonce. YP (73), YP (74), YP (75). *)
      let transaction_state =
        transaction_state.^$(TransactionState.account sender) <-
          (fun sender_account ->
            { sender_account with
              balance = U256.(sender_account.balance - total_fee)
            ; nonce = U64.(sender_account.nonce + one) } )
      in

      (* Process EIP-7702 authorizations. *)
      let transaction_state = List.fold_left process_authorization transaction_state legal_authorities in

      (* Note that the access set is initialized after authorizations are processed. In particular, if the
         recipient changes delegation, it is the new delegation that is warmed up. *)
      (* YP (77) *)
      let transaction_state =
        TransactionState.initialize_access_sets tx transaction_state Precompiles.precompile_addresses
      in

      (* YP (81) *)
      let available_gas = Gas.(Transaction.gas_limit tx - intrinsic_gas) in
      let message = prepare_message sender available_gas tx transaction_state.world_state in
      (* YP (76) *)
      let result, transaction_state = Host.call_from_eoa tx message transaction_state in

      (* Bump the emptying transaction counter of the sender after execution finishes. This accounts
         for prior_sender_condition in Monad §6 Algorithm 4. Note that the update is idempotent so if
         the sender already appeared in an authorization its counter does not get incremented
         further. *)
      let transaction_state = bump_emptying_transaction_counter sender transaction_state in
      (result, transaction_state)
    in

    (* Propagate state changes. *)
    let block_state = {block_state with world_state = transaction_state.world_state} in

    (* Monad §2.3: unlike Ethereum, gas is not refunded to the sender. This obsoletes YP (82). *)
    (* YP (89) *)
    let tx_gas_used = Transaction.gas_limit tx in

    (* Transfer miner fees. *)
    (* YP (83), YP (85) (YP (84) does not apply as Monad does not refund gas). *)
    (* MIP-11 is inactive on MONAD_TEN (C++ MonadTraits::mip_11_active() == false). *)
    let priority_fee_per_gas = Gas.(effective_gas_price - header.base_fee_per_gas) in
    let transaction_fee = U256.of_uint_exn Gas.(tx_gas_used * priority_fee_per_gas) in
    let block_state =
      block_state.^$(BlockState.account header.beneficiary |-- Account.balance) <-
        (fun balance -> U256.(balance + transaction_fee))
    in

    (* Destroy deleted accounts. *)
    (* YP (86), YP (87). YP (88) would happen here as well, but it is implemented eagerly via the
       WorldState.account lens. *)
    let block_state =
      transaction_state.self_destruct
      |> Address.Set.to_seq
      |> Seq.fold_left
           (fun block_state destructed_account ->
             block_state.^(BlockState.account_opt destructed_account) <- None )
           block_state
    in

    (* Update gas used by the block. *)
    let block_gas_used = Gas.(block_state.gas_used + tx_gas_used) in
    let block_state = {block_state with gas_used = block_gas_used} in

    (* Add receipt and logs. *)
    let block_state = append_transaction_receipt block_state tx result transaction_state in

    return block_state

  let dispatch_transaction (block_state : BlockState.t) ((tx, sender) : Transaction.t * Address.t or_error) :
      BlockState.t or_error =
    Result.(
      let$ sender = sender in
      if Address.(sender = Chain.Monad.system_sender) then process_monad_system_transaction block_state tx
      else process_transaction block_state tx sender )

  (* YP (177) *)
  let process_withdrawal (block_state : BlockState.t) (wd : Withdrawal.t) : BlockState.t =
    let amount = U256.(of_uint_exn (U64.to_uint wd.amount) * exp ~$10 ~$9) in
    (* YP (178), YP (179) *)
    let block_state =
      block_state.^$(BlockState.account wd.recipient |-- Account.balance) <-
        (fun balance -> U256.(balance + amount))
    in
    {block_state with withdrawals_processed = List.append block_state.withdrawals_processed [wd]}

  (* Monad-specific block validation. *)
  module System_transaction_type = struct
    type t = Snapshot | On_epoch_change | Reward [@@deriving eq]

    let has_selector bytes (fn : (_, _) Staking.Contract.Function.impl) =
      Bytes.starts_with ~prefix:(Contract.Abi.Selector.to_bytes fn.signature.selector) bytes

    let can_come_before t1 t2 =
      match (t1, t2) with
      | Snapshot, On_epoch_change | Snapshot, Reward | On_epoch_change, Reward -> true
      | _ -> false

    let of_transaction (tx : Transaction.t) =
      let data = Transaction.data tx in
      if has_selector data Staking.syscall_snapshot_function then Some Snapshot
      else if has_selector data Staking.syscall_on_epoch_change_function then Some On_epoch_change
      else if has_selector data Staking.syscall_reward_function then Some Reward
      else None

    let ( = ) = equal
    let ( <> ) t1 t2 = not (t1 = t2)
  end

  let check_system_transaction
      (block : Block.t) (seen_tx_tys : System_transaction_type.t list) (new_tx : Transaction.t) :
      System_transaction_type.t list or_error =
    (* A block may include up to one of each system transaction kind, and they must always come in
       the prescribed order: Snapshot → On_epoch_change → Reward. This function checks that a system
       transaction kind is valid and compatible with a list of already-executed system transactions. *)
    let open Result in
    let$ new_tx_ty =
      Option.to_result
        (System_transaction_type.of_transaction new_tx)
        ~none:(Error.Invalid_block {block; reason = Unknown_system_transaction})
    in
    let open System_transaction_type in
    let$ () =
      when_
        (new_tx_ty = Reward && U256.(Transaction.value new_tx > Staking.max_block_reward))
        (invalid_block block Invalid_reward_value)
    in
    match seen_tx_tys with
    | last_tx_ty :: _ when last_tx_ty = new_tx_ty -> invalid_block block Duplicate_system_transaction
    | last_tx_ty :: _ when not (can_come_before last_tx_ty new_tx_ty) ->
        invalid_block block System_transaction_out_of_order
    | _ -> return (new_tx_ty :: seen_tx_tys)

  (** [validate_monad_block block] checks that [block] satisfies the validity conditions specific
      to Monad system transactions, namely:
      1. System transactions appear only at the beginning of the transaction list.
      2. System transactions appear in the correct order and with no duplicates.
      3. Each system transaction is of a valid system transaction type.
      Since this requires recovering all the transaction senders, which can be expensive,
      [validate_monad_block] returns these as a list. *)
  let validate_monad_block (block : Block.t) : (Transaction.t * Address.t or_error) list or_error =
    let open Result in
    let txs_and_senders = List.map (fun tx -> (tx, recover_sender block tx)) block.transactions in

    let is_system_transaction = function
      | _, Ok sender -> Address.(sender = Chain.Monad.system_sender)
      | _, Error _ -> false
    in

    (* System transactions should only come first. *)
    let system_transactions =
      List.take_while is_system_transaction txs_and_senders |> List.map (fun (tx, _sender) -> tx)
    in

    let$ () =
      when_
        (List.exists is_system_transaction (List.drop (List.length system_transactions) txs_and_senders))
        (invalid_block block System_transaction_not_first)
    in

    let$ () = ignore <$> List.fold_leftM ~f:(check_system_transaction block) [] system_transactions in
    return txs_and_senders

  (* YP (60) *)
  let validate_block (world_state : WorldState.t) (block : Block.t) : unit or_error =
    let open Result in
    let header = block.header in

    let parent = List.hd world_state.history in

    (* YP (47) *)
    let$ () = when_ Uint.(header.number <> parent.header.number + one) (invalid_block block Invalid_number) in

    (* YP (48) *)
    (* TODO: adapt to account for Monad base fee update rules. *)

    (* YP (54). YP (55) does not apply as Monad has no London transition block. *)
    let max_gas_limit_update = Gas.(parent.header.gas_limit / ~$1024) in
    let$ () =
      when_
        ( Gas.(header.gas_limit < ~$5_000)
        || Gas.(header.gas_limit >= parent.header.gas_limit + max_gas_limit_update)
        || Gas.(header.gas_limit <= parent.header.gas_limit - max_gas_limit_update) )
        (invalid_block block Invalid_gas_limit)
    in

    let$ () = when_ Gas.(header.gas_used > header.gas_limit) (invalid_block block Gas_above_limit) in

    (* YP (56), however note that Monad's shorter interval between blocks requires a weaker comparison. *)
    let$ () =
      when_ U256.(header.timestamp < parent.header.timestamp) (invalid_block block Invalid_timestamp)
    in

    (* YP (57) *)
    let$ () =
      when_
        ( B32.(header.ommers_hash <> Crypto.keccak_256 Rlp.(encode (List [])))
        || not (List.is_empty block.ommers) )
        (invalid_block block Nonempty_ommers)
    in

    (* YP (58). No historical Monad revision has supported PoW, therefore YP (174), YP (175) and YP (176)
       are absent. *)
    let$ () = when_ Uint.(header.difficulty <> zero) (invalid_block block Nonzero_difficulty) in

    (* YP (59) *)
    let$ () = when_ B8.(header.nonce <> zeros) (invalid_block block Nonzero_nonce) in

    let$ () = when_ (Bytes.length block.header.extra_data > 32) (invalid_block block Extra_data_too_long) in

    return ()

  (* Process an Ethereum system message call as in EIP-2935, EIP-4788. *)
  let process_ethereum_system_message (block_state : BlockState.t) (addr : Address.t) (data : Bytes.t) =
    let code = block_state.^(BlockState.account addr).code in
    if Bytes.(code = empty) then (None, block_state)
    else
      let message =
        Evmc.Message.
          { sender = Chain.Ethereum.system_sender
          ; kind = Call
          ; static = false
          ; delegated = false
          ; depth = 0l
          ; gas = Gas.(to_uint64 system_transaction_gas)
          ; value = U256.zero
          ; recipient = addr
          ; input_data = data
          ; create2_salt = B32.zeros
          ; code_address = addr
          ; code
          ; memory_capacity = Uint.to_uint32 Vm.Memory.max_memory_usage }
      in
      let transaction_state =
        TransactionState.
          { initial_world_state = block_state.world_state
          ; world_state = block_state.world_state
          ; current_block = block_state.current_block
          ; transient_storage = Address.Map.empty
          ; accounts_created_in_current_transaction = Address.Set.empty
          ; tx_origin = Chain.Ethereum.system_sender
          ; tx_gas_price = Uint.zero
          ; tx_gas_limit = Uint.zero
          ; self_destruct = Address.Set.empty
          ; logs = []
          ; refund = U256.zero
          ; accessed_addresses = Address.Set.empty
          ; accessed_keys = StorageKey.Set.empty
          ; written_pages = StorageKey.Set.empty
          ; page_growth = StorageKey.Map.empty }
      in
      let result, transaction_state = Host.call message transaction_state in
      assert (Evmc.Result.StatusCode.is_success result.status_code) ;
      (* Update block state with storage changes. As per the relevant EIPs, a system message call
         does not warm up accounts or storage slots, and it does not count towards the block gas
         limit. *)
      (Some result, {block_state with world_state = transaction_state.world_state})

  let beacon_roots_address = Address.of_hex_string "000F3df6D732807Ef1319fB7B8bB8522d0Beac02"
  let history_storage_address = Address.of_hex_string "0000f90827f1c53a10cb7a02335b175320002935"

  let validate_input_block_against_output ~(input_block : Block.t) ~(output_block : Block.t) =
    let open Result in
    let input_header = input_block.header in
    let output_header = output_block.header in

    let$ () =
      when_
        B32.(input_header.state_root <> output_header.state_root)
        (invalid_block input_block (Wrong_merkle_root {kind = `State; expected = output_header.state_root}))
    in
    let$ () =
      when_
        B32.(input_header.receipts_root <> output_header.receipts_root)
        (invalid_block input_block
           (Wrong_merkle_root {kind = `Receipts; expected = output_header.receipts_root}) )
    in
    let$ () =
      when_
        B32.(input_header.withdrawals_root <> output_header.withdrawals_root)
        (invalid_block input_block
           (Wrong_merkle_root {kind = `Withdrawals; expected = output_header.withdrawals_root}) )
    in
    let$ () =
      when_
        B32.(input_header.transactions_root <> output_header.transactions_root)
        (invalid_block input_block
           (Wrong_merkle_root {kind = `Transactions; expected = output_header.transactions_root}) )
    in

    let$ () =
      when_
        Bloom.(input_header.logs_bloom <> output_header.logs_bloom)
        (invalid_block input_block (Wrong_logs_bloom {expected = output_header.logs_bloom}))
    in

    let$ () =
      when_
        Gas.(input_header.gas_used <> output_header.gas_used)
        (invalid_block input_block (Wrong_gas_used {expected = output_header.gas_used}))
    in

    let$ () =
      when_
        B32.(input_header.parent_hash <> output_header.parent_hash)
        (invalid_block input_block (Wrong_parent_hash {expected = output_header.parent_hash}))
    in

    assert (Block.(input_block = output_block)) ;

    return ()

  (** Monad-specific block-level updates, executed after Ethereum system messages and before any
      transactions in the block. Currently this only consists of clearing the proposer id from the
      staking contract's storage. *)
  let process_monad_block_updates (block_state : BlockState.t) : BlockState.t =
    match block_state.^(BlockState.account_opt Staking.address) with
    | None -> block_state
    | Some _ ->
        block_state.^(BlockState.account Staking.address
                      |-- Account.storage
                      |-- Staking.Contract.Storage.Loc.storage_lens Staking.Variables.proposer_val_id) <-
          Staking.Val_id.zero

  (** MIP-11: Distribute collected priority fees at block epilogue.
      Matches [staking::distribute_priority_fees] in C++ [priority_fee.cpp:34-68]. *)
  let distribute_priority_fees (block_state : BlockState.t) : BlockState.t or_error =
    let fees = block_state.^(BlockState.account Staking.priority_fee_dist_address |-- Account.balance) in
    if U256.(fees = zero) then Ok block_state
    else
      (* Drain unconditionally outside rollback so failed distribution burns fees. *)
      let block_state =
        block_state.^$(BlockState.account Staking.priority_fee_dist_address |-- Account.balance) <-
          (fun balance -> U256.(balance - fees))
      in
      let tx_state =
        TransactionState.
          { empty with
            initial_world_state = block_state.world_state
          ; world_state = block_state.world_state
          ; current_block = block_state.current_block }
      in
      let tx_state =
        tx_state.^$(Staking.staking_account |-- Account.balance) <- (fun balance -> U256.(balance + fees))
      in
      match Staking.distribute_priority_fees fees tx_state with
      | Ok (), tx_state' -> Ok {block_state with world_state = tx_state'.world_state}
      | Error Staking.Error.Unknown_validator, _ -> Ok block_state
      | Error _, _ -> invalid_block block_state.current_block Priority_fee_distribution_error

  (** Monad state transition function (YP (2)). [process_block ~verify state block] returns the new state
      after executing the Monad block [block] from initial state [state]. If [verify] is [true], the final
      state roots are compared with the state roots in the input block and an error is returned in case of
      mismatch. *)
  let process_block ~verify (world_state : WorldState.t) (block : Block.t) : WorldState.t or_error =
    let open Result in
    let$ () = validate_block world_state block in

    (* Monad-specific validity conditions. This implicitly requires recovering the sender of
       each transaction, so we reuse the work. *)
    let$ txs_and_senders = validate_monad_block block in

    (* The state at this point corresponds to the initiation state Γ(B) in YP (182) *)
    let block_state = BlockState.make world_state block in

    (* EIP-4788 *)
    let block_state =
      let parent_beacon_block_root = block_state.current_block.header.parent_beacon_block_root in
      (* Ignore call result as per EIP-4788. *)
      let _, block_state =
        process_ethereum_system_message block_state beacon_roots_address
          (B32.to_bytes parent_beacon_block_root)
      in
      block_state
    in

    (* EIP-2935 *)
    let block_state =
      let parent_hash = Block.hash (List.hd world_state.history) in
      (* Ignore call result as per EIP-2935. *)
      let _, block_state =
        process_ethereum_system_message block_state history_storage_address (B32.to_bytes parent_hash)
      in
      block_state
    in

    (* Monad-specific block-level updates. *)
    let block_state = process_monad_block_updates block_state in

    (* Process block transactions. *)
    (* YP (4), YP (189). The result of the fold is 𝓁(σ) as defined in YP (6). *)
    let$ block_state = List.fold_leftM ~f:dispatch_transaction block_state txs_and_senders in

    (* Process block withdrawals. *)
    (* YP (180) *)
    let block_state = List.fold_left process_withdrawal block_state block.withdrawals in

    (* MIP-11 priority fee distribution is inactive on MONAD_TEN
       (matches C++ execute_block.cpp where mip_11_active() == false). *)

    (* Compute roots and add the finalized block to the blockchain. *)
    let finalized_block = BlockState.finalize_current_block block_state in

    let$ () =
      if verify then validate_input_block_against_output ~input_block:block ~output_block:finalized_block
      else return ()
    in
    return {block_state.world_state with history = finalized_block :: world_state.history}
end
