open Alcotest
open Monad_lib
open Test_utils
open Test_utils.Utils
open Numeric
open Byte_string
open Chain.Ethereum
open State
open Lens.Infix

open Staking
open Staking.Contract

module Params = Monad_ten
module Exec = Execution.Make (Params)
module Evm = Utils.Make (Params)

let addr = Address.of_hex_string
let balance a = TransactionState.account a |-- Account.balance

let execution_error =
  Alcotest.testable (Fmt.of_to_string Execution.Error.to_string) Execution.Error.equal

let system_key =
  B32.of_hex_string "b0358e6d701a955d9926676f227e40172763296b317ff554e49cdf2c2c35f8a7"

let sign_legacy ?(key = system_key) (tx : Transaction.legacy_tx) =
  let open Libsecp256k1.External in
  let secret_key = Key.read_sk_exn Crypto.context (Bigstring.of_string (B32.to_bytes key)) in
  let hash = Transaction.signing_hash Params.chain_id (Legacy tx) in
  let signature =
    Sign.sign_recoverable_exn Crypto.context ~sk:secret_key (Bigstring.of_string (B32.to_bytes hash))
    |> Sign.to_bytes Crypto.context
  in
  Transaction.Legacy
    { tx with
      r = U256.of_repr (B32.init (fun i -> signature.{i}))
    ; s = U256.of_repr (B32.init (fun i -> signature.{i + 32}))
    ; v = U256.of_int (27 + Char.code signature.{64}) }

let calldata (fn : ('i, 'o) Function.impl) (input : 'i) =
  let selector = Abi.Selector.to_bytes fn.signature.selector in
  let args = Type.(enc (tuple fn.signature.input)) input |> List.map B32.to_bytes in
  Bytes.concat Bytes.empty (selector :: args)

let make_tx_state (ws : WorldState.t) : TransactionState.t =
  TransactionState.{empty with initial_world_state = ws; world_state = ws}

let run_add_validator ~auth_address ~stake ~commission ~secp_seed ~bls_seed (ws : WorldState.t) =
  let secp_pk, secp_sk = Crypto.Secp.gen_keypair secp_seed in
  let bls_pk, bls_sk = Crypto.Bls.gen_keypair bls_seed in
  let secp_bytes = B33.to_bytes (Crypto.Secp.pk_to_bytes secp_pk) in
  let bls_bytes = B48.to_bytes (Crypto.Bls.pk_to_bytes bls_pk) in
  let payload =
    Bytes.concat Bytes.empty
      [ secp_bytes
      ; bls_bytes
      ; Address.to_bytes auth_address
      ; U256.to_repr_bytes stake
      ; U256.to_repr_bytes commission ]
  in
  let secp_sig = Crypto.Secp.signature_to_bytes (Crypto.Secp.sign secp_sk payload) in
  let bls_sig = Crypto.Bls.signature_to_bytes (Crypto.Bls.sign bls_sk payload) in
  let msg =
    Abi.Signature.input_to_message ~prepend_selector:true ~value:stake ~sender:auth_address
      ~recipient:staking_address ~gas:100_000_000L
      ~memory_capacity:(Uint.to_uint32 Evm.Evm.Vm.Memory.max_memory_usage)
      add_validator_function.signature (payload, secp_sig, bls_sig)
  in
  let ts = make_tx_state ws in
  let ts = ts.^$(balance staking_address) <- (fun b -> U256.(b + stake)) in
  let result, ts = Staking.precompile msg ts in
  expect_result_status Success result ;
  let val_id = Result.get_ok (Type.dec_bytes Val_id.t result.output_data) in
  let sign_addr = Crypto.Secp.address_of_pubkey secp_pk in
  (val_id, sign_addr, ts.world_state)

let run_delegate ~val_id ~delegator ~stake (ws : WorldState.t) =
  let msg =
    Abi.Signature.input_to_message ~prepend_selector:true ~value:stake ~sender:delegator
      ~recipient:staking_address ~gas:100_000_000L
      ~memory_capacity:(Uint.to_uint32 Evm.Evm.Vm.Memory.max_memory_usage)
      delegate_function.signature val_id
  in
  let ts = make_tx_state ws in
  let ts = ts.^$(balance staking_address) <- (fun b -> U256.(b + stake)) in
  let result, ts = Staking.precompile msg ts in
  expect_result_status Success result ;
  ts.world_state

let run_claim_rewards ~val_id ~delegator (ws : WorldState.t) =
  let msg =
    Abi.Signature.input_to_message ~prepend_selector:true ~value:U256.zero ~sender:delegator
      ~recipient:staking_address ~gas:100_000_000L
      ~memory_capacity:(Uint.to_uint32 Evm.Evm.Vm.Memory.max_memory_usage)
      claim_rewards_function.signature val_id
  in
  let result, ts = Staking.precompile msg (make_tx_state ws) in
  expect_result_status Success result ;
  ts.world_state

let run_syscall (fn : ('i, 'o) Function.impl) ?(value = U256.zero) (input : 'i) (ws : WorldState.t) =
  let msg =
    Abi.Signature.input_to_message ~prepend_selector:true ~value ~sender:Chain.Monad.system_sender
      ~recipient:staking_address ~gas:0L
      ~memory_capacity:(Uint.to_uint32 Evm.Evm.Vm.Memory.max_memory_usage)
      fn.signature input
  in
  let result, ts = Staking.staking_syscalls msg (make_tx_state ws) in
  expect_result_status Success result ;
  ts.world_state

let skip_to_next_epoch (ws : WorldState.t) =
  let epoch, _ =
    Storage.M.(!$Variables.epoch) (make_tx_state ws)
  in
  let next_epoch = Result.get_ok Epoch.(epoch + 1) in
  ws |> run_syscall syscall_snapshot_function () |> run_syscall syscall_on_epoch_change_function next_epoch

let pull_delegator_rewards ~val_id ~delegator (ws : WorldState.t) =
  let msg =
    Abi.Signature.input_to_message ~prepend_selector:true ~value:U256.zero ~sender:delegator
      ~recipient:staking_address ~gas:100_000_000L
      ~memory_capacity:(Uint.to_uint32 Evm.Evm.Vm.Memory.max_memory_usage)
      get_delegator_function.signature (val_id, delegator)
  in
  let result, ts = Staking.precompile msg (make_tx_state ws) in
  expect_result_status Success result ;
  let _, _, rewards, _, _, _, _ =
    Result.get_ok (Type.dec_bytes get_delegator_function.signature.output result.output_data)
  in
  (rewards, ts.world_state)

let run_distribute (ws : WorldState.t) =
  let bs = BlockState.make ws Block.empty in
  Exec.distribute_priority_fees bs

let ws_balance a (ws : WorldState.t) = ws.^(WorldState.account a |-- Account.balance)

let seed n = U256.to_repr (U256.of_int n)

let setup_active_validator ?(commission = U256.zero) () =
  let auth = addr "0xdeadbeef" in
  let ws = WorldState.empty in
  let ws = run_syscall syscall_on_epoch_change_function Epoch.one ws in
  let val_id, sign_addr, ws =
    run_add_validator ~auth_address:auth ~stake:active_validator_stake ~commission ~secp_seed:(seed 1)
      ~bls_seed:(seed 2) ws
  in
  let ws = skip_to_next_epoch ws in
  (val_id, sign_addr, auth, ws)

let test_empty_block () =
  let ws = WorldState.empty in
  let bs = expect_ok ~err_kind:execution_error (run_distribute ws) in
  check u256 "dist balance is 0" U256.zero (ws_balance priority_fee_dist_address bs.world_state) ;
  check u256 "staking balance unchanged" U256.zero (ws_balance staking_address bs.world_state)

let test_e2e () =
  let val_id, sign_addr, auth, ws = setup_active_validator () in
  let staking_before = ws_balance staking_address ws in
  let reward = U256.(~$10 * mon) in
  let ws = run_syscall syscall_reward_function ~value:reward sign_addr ws in
  let tx_fee = U256.(~$5 * mon) in
  let ws =
    ws
    |> collect_priority_fee tx_fee
    |> collect_priority_fee tx_fee
    |> collect_priority_fee tx_fee
    |> collect_priority_fee tx_fee
  in
  let total_fees = U256.(~$20 * mon) in
  check u256 "collected fees" total_fees (ws_balance priority_fee_dist_address ws) ;
  let bs = expect_ok ~err_kind:execution_error (run_distribute ws) in
  let ws = bs.world_state in
  check u256 "dist drained" U256.zero (ws_balance priority_fee_dist_address ws) ;
  check u256 "staking credited" U256.(staking_before + reward + total_fees) (ws_balance staking_address ws) ;
  let ws = run_claim_rewards ~val_id ~delegator:auth ws in
  check u256 "auth claimed full reward + fees" U256.(reward + total_fees) (ws_balance auth ws) ;
  check u256 "staking returned to principal" staking_before (ws_balance staking_address ws)

let test_above_max_external_reward () =
  let val_id, sign_addr, auth, ws = setup_active_validator () in
  let ws = run_syscall syscall_reward_function ~value:U256.zero sign_addr ws in
  let staking_before = ws_balance staking_address ws in
  let huge_fees = U256.(max_external_reward + mon) in
  let ws = collect_priority_fee huge_fees ws in
  let bs = expect_ok ~err_kind:execution_error (run_distribute ws) in
  let ws = bs.world_state in
  check u256 "dist drained" U256.zero (ws_balance priority_fee_dist_address ws) ;
  check u256 "staking credited uncapped" U256.(staking_before + huge_fees) (ws_balance staking_address ws) ;
  let rewards, _ = pull_delegator_rewards ~val_id ~delegator:auth ws in
  check u256 "auth accrued uncapped fees" huge_fees rewards

let test_no_reward_txn_burns () =
  let val_id, _sign_addr, auth, ws = setup_active_validator () in
  let staking_before = ws_balance staking_address ws in
  let total_fees = U256.(~$10 * mon) in
  let ws = collect_priority_fee total_fees ws in
  let bs = expect_ok ~err_kind:execution_error (run_distribute ws) in
  let ws = bs.world_state in
  check u256 "dist drained" U256.zero (ws_balance priority_fee_dist_address ws) ;
  check u256 "staking unchanged (fees burned)" staking_before (ws_balance staking_address ws) ;
  let rewards, _ = pull_delegator_rewards ~val_id ~delegator:auth ws in
  check u256 "no rewards accrued" U256.zero rewards

let test_non_unknown_error_fails_block () =
  let val_id, sign_addr, _auth, ws = setup_active_validator () in
  let ws = run_syscall syscall_reward_function ~value:U256.zero sign_addr ws in
  (* Force accumulator overflow to trigger a non-Unknown_validator error. *)
  let ts = make_tx_state ws in
  let _, ts =
    Storage.M.(
      let$ ve = !$(Variables.val_execution val_id) in
      Variables.val_execution val_id $= {ve with rewards_per_token = U256.max_t} )
      ts
  in
  let ws = collect_priority_fee U256.(~$10 * mon) ts.world_state in
  let expected =
    Execution.Error.Invalid_block {block = Block.empty; reason = Priority_fee_distribution_error}
  in
  expect_error execution_error expected (run_distribute ws)

let test_100_percent_commission () =
  let val_id, sign_addr, auth, ws = setup_active_validator ~commission:mon () in
  let ws = run_syscall syscall_reward_function ~value:U256.zero sign_addr ws in
  let staking_before = ws_balance staking_address ws in
  let fees = U256.(~$10 * mon) in
  let ws = collect_priority_fee fees ws in
  let bs = expect_ok ~err_kind:execution_error (run_distribute ws) in
  let ws = bs.world_state in
  check u256 "dist drained" U256.zero (ws_balance priority_fee_dist_address ws) ;
  check u256 "staking credited full commission" U256.(staking_before + fees) (ws_balance staking_address ws) ;
  let rewards, _ = pull_delegator_rewards ~val_id ~delegator:auth ws in
  check u256 "auth got 100% commission" fees rewards

let test_delegator_share_dust_burns () =
  let commission_rate = U256.(mon / ~$5) in
  let val_id, sign_addr, auth, ws = setup_active_validator ~commission:commission_rate () in
  let ws = run_syscall syscall_reward_function ~value:U256.zero sign_addr ws in
  let staking_before = ws_balance staking_address ws in
  let fees = U256.of_int 1_200_000_000 in
  let auth_share = U256.(fees * commission_rate / mon) in
  let ws = collect_priority_fee fees ws in
  let bs = expect_ok ~err_kind:execution_error (run_distribute ws) in
  let ws = bs.world_state in
  check u256 "dist drained" U256.zero (ws_balance priority_fee_dist_address ws) ;
  check u256 "staking credited only auth share (dust burned)"
    U256.(staking_before + auth_share)
    (ws_balance staking_address ws) ;
  let rewards, _ = pull_delegator_rewards ~val_id ~delegator:auth ws in
  check u256 "auth got commission share" auth_share rewards

let test_uniform_pool_split () =
  let commission_rate = U256.(mon / ~$10) in
  let auth = addr "0xdeadbeef" in
  let d1 = addr "0xaaaa" in
  let d2 = addr "0xbbbb" in
  let ws = run_syscall syscall_on_epoch_change_function Epoch.one WorldState.empty in
  let val_id, sign_addr, ws =
    run_add_validator ~auth_address:auth ~stake:active_validator_stake ~commission:commission_rate
      ~secp_seed:(seed 10) ~bls_seed:(seed 11) ws
  in
  let ws = run_delegate ~val_id ~delegator:d1 ~stake:active_validator_stake ws in
  let ws = run_delegate ~val_id ~delegator:d2 ~stake:active_validator_stake ws in
  let ws = skip_to_next_epoch ws in
  let ws = run_syscall syscall_reward_function ~value:U256.zero sign_addr ws in
  let ws = collect_priority_fee U256.(~$10 * mon) ws in
  let bs = expect_ok ~err_kind:execution_error (run_distribute ws) in
  let ws = bs.world_state in
  let r_auth, ws = pull_delegator_rewards ~val_id ~delegator:auth ws in
  let r_d1, ws = pull_delegator_rewards ~val_id ~delegator:d1 ws in
  let r_d2, _ = pull_delegator_rewards ~val_id ~delegator:d2 ws in
  check u256 "auth gets 1 MON commission + 3 MON pool = 4 MON" U256.(~$4 * mon) r_auth ;
  check u256 "d1 gets 3 MON" U256.(~$3 * mon) r_d1 ;
  check u256 "d2 gets 3 MON" U256.(~$3 * mon) r_d2

let test_block_level_priority_fee_routing () =
  let val_id, sign_addr, auth, ws = setup_active_validator () in
  let sender_key = seed 42 in
  let sender_addr = Crypto.Secp.address_of_pubkey (fst (Crypto.Secp.gen_keypair sender_key)) in
  let beneficiary_addr = addr "0xb0b0" in
  let recipient = addr "0xa1ce" in
  let genesis =
    Block.
      { header =
          { Header.empty with
            number = Uint.zero
          ; gas_limit = Gas.of_int 30_000_000
          ; timestamp = U256.zero }
      ; transactions = []
      ; ommers = []
      ; withdrawals = [] }
  in
  let ws = {ws with history = [genesis]} in
  let ws = ws.^(WorldState.account sender_addr |-- Account.balance) <- U256.(~$10 * mon) in
  let staking_before = ws_balance staking_address ws in
  let reward_tx =
    sign_legacy
      { nonce = U64.zero
      ; gas_limit = Uint.zero
      ; value = U256.zero
      ; r = U256.zero
      ; s = U256.zero
      ; to_ = Some staking_address
      ; data = calldata syscall_reward_function sign_addr
      ; gas_price = Uint.zero
      ; v = U256.of_int 27 }
  in
  let tx_gas_limit = Uint.of_int 21_000 in
  let tx_gas_price = Uint.of_int 1_000_000_000 in
  let expected_fee = U256.of_uint_exn Uint.(tx_gas_limit * tx_gas_price) in
  let user_tx =
    sign_legacy ~key:sender_key
      { nonce = U64.zero
      ; gas_limit = tx_gas_limit
      ; value = U256.zero
      ; r = U256.zero
      ; s = U256.zero
      ; to_ = Some recipient
      ; data = Bytes.empty
      ; gas_price = tx_gas_price
      ; v = U256.of_int 27 }
  in
  let block =
    Block.
      { header =
          { Header.empty with
            number = Uint.one
          ; ommers_hash = Crypto.keccak_256 Rlp.(encode (List []))
          ; gas_limit = Gas.of_int 30_000_000
          ; gas_used = tx_gas_limit
          ; timestamp = U256.one
          ; beneficiary = beneficiary_addr
          ; base_fee_per_gas = Gas.zero }
      ; transactions = [reward_tx; user_tx]
      ; ommers = []
      ; withdrawals = [] }
  in
  let ws' = expect_ok ~err_kind:execution_error (Exec.process_block ~verify:false ws block) in
  check u256 "beneficiary gets priority fee on MONAD_TEN (MIP-11 inactive)" expected_fee
    (ws_balance beneficiary_addr ws') ;
  check u256 "dist address untouched on MONAD_TEN" U256.zero (ws_balance priority_fee_dist_address ws') ;
  check u256 "staking balance unchanged by user tx priority fee" staking_before
    (ws_balance staking_address ws') ;
  let rewards, _ = pull_delegator_rewards ~val_id ~delegator:auth ws' in
  check u256 "proposer delegator receives 0 priority fee on MONAD_TEN" U256.zero rewards

let test_chain_id_guard_before_sender_recovery () =
  let wrong_chain = Uint.(Params.chain_id + one) in
  let make_typed =
    [ ( "AccessList"
      , Transaction.AccessList
          { chain_id = wrong_chain
          ; nonce = U64.zero
          ; gas_limit = Uint.of_int 30_000
          ; value = U256.zero
          ; r = U256.zero
          ; s = U256.zero
          ; y_parity = U8.zero
          ; to_ = Some Address.zero
          ; data = Bytes.empty
          ; gas_price = Uint.zero
          ; access_list = [] } )
    ; ( "FeeMarket"
      , Transaction.FeeMarket
          { chain_id = wrong_chain
          ; nonce = U64.zero
          ; gas_limit = Uint.of_int 30_000
          ; value = U256.zero
          ; r = U256.zero
          ; s = U256.zero
          ; y_parity = U8.zero
          ; to_ = Some Address.zero
          ; data = Bytes.empty
          ; max_fee_per_gas = Uint.zero
          ; max_priority_fee_per_gas = Uint.zero
          ; access_list = [] } )
    ; ( "SetCode"
      , Transaction.SetCode
          { chain_id = wrong_chain
          ; nonce = U64.zero
          ; gas_limit = Uint.of_int 30_000
          ; value = U256.zero
          ; r = U256.zero
          ; s = U256.zero
          ; y_parity = U8.zero
          ; to_ = Address.zero
          ; data = Bytes.empty
          ; max_fee_per_gas = Uint.zero
          ; max_priority_fee_per_gas = Uint.zero
          ; access_list = []
          ; authorization_list = [] } ) ]
  in
  List.iter
    (fun (name, tx) ->
      let block = {Block.empty with transactions = [tx]} in
      let txs_and_senders = expect_ok ~err_kind:execution_error (Exec.validate_monad_block block) in
      match txs_and_senders with
      | [(_, Error (Execution.Error.Invalid_transaction {reason = Wrong_chain_id; _}))] -> ()
      | _ -> Alcotest.fail (name ^ ": expected Wrong_chain_id without exception") )
    make_typed

let () =
  run "MIP-11 priority fee distribution and chain-ID guard"
    [ ( "Priority fee distribution"
      , [ test_case "empty block" `Quick test_empty_block
        ; test_case "e2e collect + distribute + claim" `Quick test_e2e
        ; test_case "above max_external_reward (uncapped)" `Quick test_above_max_external_reward
        ; test_case "no reward syscall burns fees" `Quick test_no_reward_txn_burns
        ; test_case "non-Unknown_validator error fails block" `Quick test_non_unknown_error_fails_block
        ; test_case "100% commission goes to auth" `Quick test_100_percent_commission
        ; test_case "delegator share dust burned, auth gets commission" `Quick
            test_delegator_share_dust_burns
        ; test_case "uniform 3-delegator pool split" `Quick test_uniform_pool_split
        ; test_case "end-to-end process_block priority fee routing" `Quick
            test_block_level_priority_fee_routing ] )
    ; ( "Chain-ID guard"
      , [test_case "typed transactions reject wrong chain ID without raising" `Quick
           test_chain_id_guard_before_sender_recovery] ) ]
