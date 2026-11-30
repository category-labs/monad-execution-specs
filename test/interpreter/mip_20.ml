(* MIP-20: Linear code-loading costs. *)

open Test_utils
open Test_utils.Utils
open Monad_lib
open Numeric
open Byte_string
open Chain.Ethereum
open State
open Alcotest

module Next = Test_utils.Utils.Make (Monad_next)
module Ten = Test_utils.Utils.Make (Monad_ten)

let op o = Opcode.to_bytes o
let push_int i = Program.push (U256.of_int i)
let push_addr a = Program.push (Address.to_u256 a)

let addr i = Address.of_u256_truncating (U256.of_int (0xaa00 + i))

(** Code of [n] bytes consisting only of STOPs, so that calling it consumes no gas in the callee. *)
let stops n = Bytes.make n '\x00'

let code_hash code = Crypto.keccak_256 code

(** STATICCALL [a] with no input or output, leaving the result on the stack. *)
let staticcall a =
  push_int 0 ^ push_int 0 ^ push_int 0 ^ push_int 0 ^ push_addr a ^ push_int 0xffff ^ op Staticcall

(** EXTCODECOPY [size] bytes of the code of [a] at [offset] into memory at 0. *)
let extcodecopy a ~offset ~size = push_int size ^ push_int offset ^ push_int 0 ^ push_addr a ^ op Extcodecopy

let extcodesize a = push_addr a ^ op Extcodesize

let with_accounts (accounts : (Address.t * Bytes.t) list) env =
  List.fold_left
    (fun env (a, code) ->
      env.^(State.TransactionState.account ~keep_empty:true a) <- {Account.empty with nonce = U64.one; code} )
    env accounts

let initial_gas = 1_000_000L

let run_with test_message ?(gas = initial_gas) ?(status = Evmc.Result.StatusCode.Success) accounts code =
  let result, state =
    test_message ~prepare_env:(with_accounts accounts) ~check_result:(expect_result_status status)
      {(Next.bytecode_to_call_message code) with gas}
  in
  (Int64.(initial_gas - result.Evmc.Result.gas_left), state)

let gas_used_next ?gas ?status accounts code =
  run_with
    (fun ~prepare_env ~check_result msg -> Next.test_message ~prepare_env ~check_result msg)
    ?gas ?status accounts code

let gas_used_ten accounts code =
  run_with
    (fun ~prepare_env ~check_result msg -> Ten.test_message ~prepare_env ~check_result msg)
    accounts code

let g_code n = Gas.to_int64 (Gas.code_load_cost ~code_size:(Uint.of_int n))

let check_gas ~msg ~expected ~actual = check' int64 ~msg ~expected ~actual

let is_warm state code = B32.Set.mem (code_hash code) state.State.TransactionState.accessed_code_hashes

let check_warm ~msg state code expected = check' bool ~msg ~expected ~actual:(is_warm state code)

(* Accounts used throughout: [x] and [x'] share the same 100-byte code, [y] has empty code. *)
let x = addr 1
let x' = addr 2
let y = addr 3
let code_x = stops 100
let accounts = [(x, code_x); (x', code_x); (y, Bytes.empty)]

let tests_calls =
  [ test_case "Cold code load charges G_code" `Quick (fun () ->
        let with_code, state = gas_used_next accounts (staticcall x) in
        let without_code, _ = gas_used_next accounts (staticcall y) in
        check_gas ~msg:"Difference is G_code" ~expected:(g_code 100) ~actual:Int64.(with_code - without_code) ;
        check_warm ~msg:"Code is warm after the call" state code_x true )
  ; test_case "Warm code load does not charge G_code" `Quick (fun () ->
        let twice, _ = gas_used_next accounts (staticcall x ^ staticcall x) in
        let once, _ = gas_used_next accounts (staticcall x) in
        let twice_empty, _ = gas_used_next accounts (staticcall y ^ staticcall y) in
        let once_empty, _ = gas_used_next accounts (staticcall y) in
        check_gas ~msg:"Second call costs the same as a warm call to empty code"
          ~expected:Int64.(twice_empty - once_empty)
          ~actual:Int64.(twice - once) )
  ; test_case "Code is warmed by hash, not by address" `Quick (fun () ->
        let both, _ = gas_used_next accounts (staticcall x ^ staticcall x') in
        let single, _ = gas_used_next accounts (staticcall x) in
        let push_and_call_overhead, _ = gas_used_next [] (staticcall y) in
        check_gas ~msg:"Second address with the same code pays only the cold account access"
          ~expected:push_and_call_overhead
          ~actual:Int64.(both - single) )
  ; test_case "Insufficient gas for G_code is out-of-gas" `Quick (fun () ->
        let used, _ = gas_used_next accounts (staticcall x) in
        ignore (gas_used_next ~gas:Int64.(used - 1L) ~status:Out_of_gas accounts (staticcall x)) )
  ; test_case "G_code is charged per 4096-byte page" `Quick (fun () ->
        let cost n =
          let a = addr 7 in
          fst (gas_used_next [(a, stops n)] (staticcall a))
        in
        check_gas ~msg:"1 byte and 4096 bytes are one page" ~expected:0L ~actual:Int64.(cost 4096 - cost 1) ;
        check_gas ~msg:"4097 bytes are two pages"
          ~expected:(Gas.to_int64 Gas.code_load_page_cost)
          ~actual:Int64.(cost 4097 - cost 4096) ;
        check_gas ~msg:"Total for one page" ~expected:Int64.(4_500L + 150L) ~actual:(g_code 4096) )
  ; test_case "MONAD_TEN does not charge G_code" `Quick (fun () ->
        let with_code, _ = gas_used_ten accounts (staticcall x) in
        let without_code, _ = gas_used_ten accounts (staticcall y) in
        check_gas ~msg:"Code size does not affect gas" ~expected:0L ~actual:Int64.(with_code - without_code) )
  ; test_case "COLD_ACCOUNT_ACCESS_COST is repriced" `Quick (fun () ->
        let next, _ = gas_used_next [] (staticcall y) in
        let ten, _ = gas_used_ten [] (staticcall y) in
        check_gas ~msg:"Difference in cold access cost"
          ~expected:Gas.(to_int64 (cold_account_access_cost - mip20_cold_account_access_cost))
          ~actual:Int64.(ten - next) ) ]

let tests_delegation =
  let z = addr 4 and d = addr 5 and d_empty = addr 6 in
  let code_z = stops 300 in
  let accounts =
    [(z, code_z); (y, Bytes.empty); (d, Delegation.delegation_code z); (d_empty, Delegation.delegation_code y)]
  in
  [ test_case "Calls charge G_code for the delegation target" `Quick (fun () ->
        let delegated, state = gas_used_next accounts (staticcall d) in
        let delegated_empty, _ = gas_used_next accounts (staticcall d_empty) in
        check_gas ~msg:"Difference is G_code of the target"
          ~expected:(g_code (Bytes.length code_z))
          ~actual:Int64.(delegated - delegated_empty) ;
        check_warm ~msg:"Target code is warm" state code_z true ;
        check_warm ~msg:"Delegation indicator is not warm" state (Delegation.delegation_code z) false ) ]

let tests_extcode =
  [ test_case "EXTCODESIZE does not load code" `Quick (fun () ->
        let with_code, state = gas_used_next accounts (extcodesize x) in
        let without_code, _ = gas_used_next accounts (extcodesize y) in
        check_gas ~msg:"Code size does not affect gas" ~expected:0L ~actual:Int64.(with_code - without_code) ;
        check_warm ~msg:"Code is not warmed" state code_x false )
  ; test_case "EXTCODECOPY loads code" `Quick (fun () ->
        let with_code, state = gas_used_next accounts (extcodecopy x ~offset:99 ~size:32) in
        let without_code, _ = gas_used_next accounts (extcodecopy y ~offset:99 ~size:32) in
        check_gas ~msg:"Difference is G_code" ~expected:(g_code 100) ~actual:Int64.(with_code - without_code) ;
        check_warm ~msg:"Code is warm" state code_x true )
  ; test_case "EXTCODECOPY with zero size does not load code" `Quick (fun () ->
        let with_code, state = gas_used_next accounts (extcodecopy x ~offset:0 ~size:0) in
        let without_code, _ = gas_used_next accounts (extcodecopy y ~offset:0 ~size:0) in
        check_gas ~msg:"No G_code" ~expected:0L ~actual:Int64.(with_code - without_code) ;
        check_warm ~msg:"Code is not warmed" state code_x false )
  ; test_case "EXTCODECOPY past the end of the code does not load code" `Quick (fun () ->
        let with_code, state = gas_used_next accounts (extcodecopy x ~offset:100 ~size:32) in
        let without_code, _ = gas_used_next accounts (extcodecopy y ~offset:100 ~size:32) in
        check_gas ~msg:"No G_code" ~expected:0L ~actual:Int64.(with_code - without_code) ;
        check_warm ~msg:"Code is not warmed" state code_x false ) ]

let tests_substate =
  [ test_case "Reverted frames roll back A_c" `Quick (fun () ->
        let reverter = addr 7 in
        (* Load the code of x, then revert. *)
        let code_reverter = staticcall x ^ push_int 0 ^ push_int 0 ^ op Revert in
        let _, state = gas_used_next ((reverter, code_reverter) :: accounts) (staticcall reverter) in
        check_warm ~msg:"Reverting contract's code is warm" state code_reverter true ;
        check_warm ~msg:"Code loaded by the reverted frame is not warm" state code_x false )
  ; test_case "CREATE warms the deployed code" `Quick (fun () ->
        (* Initcode deploying the single byte 0x00: MSTORE8(0, 0); RETURN(0, 1). *)
        let initcode = Bytes.(~@"600060005360016000f3") in
        let deployed = Bytes.(~@"00") in
        let code =
          Program.(mstore (Lit U256.zero) (Lit (U256.of_bytes_be_exn initcode)))
          ^ push_int (Bytes.length initcode)
          ^ push_int (32 - Bytes.length initcode)
          ^ push_int 0
          ^ op Create
        in
        let _, state = gas_used_next [] code in
        check_warm ~msg:"Deployed code is warm" state deployed true ) ]

(* The charge for a transaction's [to] address happens in the host, before the VM starts executing. *)
let tests_transaction =
  let to_gas = 100_000L in
  let call_from_eoa ?(gas = to_gas) to_ =
    let tx =
      Transaction.Legacy
        { nonce = U64.zero
        ; gas_limit = Uint.of_int64 gas
        ; value = U256.zero
        ; r = U256.zero
        ; s = U256.zero
        ; v = U256.zero
        ; to_ = Some to_
        ; data = Bytes.empty
        ; gas_price = Uint.zero }
    in
    let msg =
      { (Next.bytecode_to_call_message Bytes.empty) with
        recipient = to_
      ; code_address = to_
      ; gas
      ; value = U256.zero }
    in
    let z = addr 4 in
    let env =
      with_accounts
        ((z, stops 300) :: (addr 5, Delegation.delegation_code z) :: accounts)
        State.TransactionState.empty
    in
    Next.Evm.Host.call_from_eoa tx msg env
  in
  let gas_used (result : Evmc.Result.t) = Int64.(to_gas - result.gas_left) in
  [ test_case "Transaction to a contract charges G_code" `Quick (fun () ->
        let result, state = call_from_eoa x in
        expect_result_status Success result ;
        check_gas ~msg:"Gas used is G_code" ~expected:(g_code 100) ~actual:(gas_used result) ;
        check_warm ~msg:"Code is warm" state code_x true )
  ; test_case "Transaction to a delegated EOA charges G_code for the target" `Quick (fun () ->
        let result, _ = call_from_eoa (addr 5) in
        expect_result_status Success result ;
        check_gas ~msg:"Gas used is G_code of the target" ~expected:(g_code 300) ~actual:(gas_used result) )
  ; test_case "Transaction to an account without code does not charge G_code" `Quick (fun () ->
        let result, _ = call_from_eoa y in
        expect_result_status Success result ;
        check_gas ~msg:"No gas used" ~expected:0L ~actual:(gas_used result) )
  ; test_case "Insufficient gas for G_code halts exceptionally" `Quick (fun () ->
        let result, state = call_from_eoa ~gas:Int64.(g_code 100 - 1L) x in
        expect_result_status Out_of_gas result ;
        check_warm ~msg:"Code is not warm" state code_x false ) ]

let () =
  run "MIP-20: Linear code-loading costs"
    [ ("Calls", tests_calls)
    ; ("Delegation", tests_delegation)
    ; ("EXTCODESIZE and EXTCODECOPY", tests_extcode)
    ; ("Warm code set", tests_substate)
    ; ("Transaction", tests_transaction) ]
