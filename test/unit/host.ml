open Monad_lib
open Monad_lib.Byte_string
open Monad_lib.Chain.Ethereum
open Monad_lib.Chain.Monad
open Lens.Infix
open Monad_lib.Numeric
open Monad_lib.State
open Test_utils
open Test_utils.Utils
open Make (Monad_nine)

let sender = Address.(~@"1111111111111111111111111111111111111111")
let recipient = Address.(~@"2222222222222222222222222222222222222222")

let dummy_tx =
  Transaction.Legacy
    { nonce = U64.zero
    ; gas_limit = Uint.(~$100_000_000)
    ; value = U256.zero
    ; r = U256.zero
    ; s = U256.zero
    ; to_ = Some recipient
    ; data = Bytes.empty
    ; gas_price = Uint.zero
    ; v = U256.zero }

let make_tx_state (world_state : WorldState.t) =
  { TransactionState.empty with
    initial_world_state = world_state
  ; world_state
  ; tx_origin = sender
  ; tx_gas_limit = Uint.(~$100_000_000) }

let make_message ~kind ?(gas = 100_000_000L) ?(value = U256.zero) ?(input_data = Bytes.empty) () =
  Evmc.Message.
    { kind
    ; static = false
    ; delegated = false
    ; depth = 0l
    ; gas
    ; recipient
    ; sender
    ; input_data
    ; value
    ; create2_salt = B32.zeros
    ; code_address = recipient
    ; code = Bytes.empty
    ; memory_capacity = Uint.to_uint32 Evm.Vm.Memory.max_memory_usage }

let test_create_oversized_code_returns_out_of_gas () =
  (* Initcode: PUSH3 (max_code_size + 1) PUSH1 0 RETURN *)
  let oversized_len = Constants.max_code_size + 1 in
  let initcode =
    Bytes.concat Bytes.empty
      [Program.push (U256.of_int oversized_len); Program.push U256.zero; Program.to_bytecode [Return]]
  in
  let msg = make_message ~kind:Create ~input_data:initcode () in
  let result, _state = Evm.Host.call_from_eoa dummy_tx msg (make_tx_state WorldState.empty) in
  expect_result_status Evmc.Result.StatusCode.Out_of_gas result ;
  Alcotest.check' Alcotest.int64 ~msg:"gas_left is zero on oversized code" ~expected:0L
    ~actual:result.gas_left ;
  Alcotest.check' Alcotest.int64 ~msg:"gas_refund is zero on oversized code" ~expected:0L
    ~actual:result.gas_refund

let test_create_ef_prefix_returns_contract_validation_failure () =
  (* Initcode: PUSH1 0xef PUSH1 0 MSTORE8 PUSH1 1 PUSH1 0 RETURN *)
  let initcode =
    Bytes.concat Bytes.empty
      [ Program.push U256.(~$0xef)
      ; Program.push U256.zero
      ; Program.to_bytecode [Mstore8]
      ; Program.push U256.one
      ; Program.push U256.zero
      ; Program.to_bytecode [Return] ]
  in
  let msg = make_message ~kind:Create ~input_data:initcode () in
  let result, _state = Evm.Host.call_from_eoa dummy_tx msg (make_tx_state WorldState.empty) in
  expect_result_status Evmc.Result.StatusCode.Contract_validation_failure result

let reserve_world_state ?(recipient_code = Bytes.empty) () =
  let ws = WorldState.empty in
  let ws = ws.^(WorldState.account sender |-- Account.balance) <- mon_to_wei U256.(~$15) in
  let ws = ws.^(WorldState.next_emptying_transaction_block_for sender) <- Uint.one in
  if Bytes.(recipient_code <> empty) then
    ws.^(WorldState.account recipient |-- Account.code) <- recipient_code
  else ws

let test_call_reserve_balance_violation () =
  let initial_gas = 100_000L in
  let msg = make_message ~kind:Call ~gas:initial_gas ~value:(mon_to_wei U256.(~$6)) () in
  let result, final_state = Evm.Host.call_from_eoa dummy_tx msg (make_tx_state (reserve_world_state ())) in
  expect_result_status Evmc.Result.StatusCode.Monad_reserve_balance_violation result ;
  Alcotest.check' Alcotest.int64 ~msg:"gas_left is preserved on CALL reserve violation" ~expected:initial_gas
    ~actual:result.gas_left ;
  Alcotest.check' Alcotest.int64 ~msg:"gas_refund is zero on reserve violation" ~expected:0L
    ~actual:result.gas_refund ;
  Alcotest.check' u256 ~msg:"sender balance is rolled back"
    ~expected:(mon_to_wei U256.(~$15))
    ~actual:final_state.^(TransactionState.account sender).balance

let test_create_reserve_balance_violation () =
  let initial_gas = 100_000L in
  let msg = make_message ~kind:Create ~gas:initial_gas ~value:(mon_to_wei U256.(~$6)) () in
  let result, final_state = Evm.Host.call_from_eoa dummy_tx msg (make_tx_state (reserve_world_state ())) in
  expect_result_status Evmc.Result.StatusCode.Monad_reserve_balance_violation result ;
  Alcotest.check' Alcotest.int64 ~msg:"gas_left is preserved on CREATE reserve violation"
    ~expected:initial_gas ~actual:result.gas_left ;
  Alcotest.check' Alcotest.int64 ~msg:"gas_refund is zero on reserve violation" ~expected:0L
    ~actual:result.gas_refund ;
  Alcotest.check' u256 ~msg:"sender balance is rolled back"
    ~expected:(mon_to_wei U256.(~$15))
    ~actual:final_state.^(TransactionState.account sender).balance

let test_failed_call_keeps_original_error_on_reserve_dip () =
  (* Infinite loop: JUMPDEST PUSH1 0 JUMP *)
  let loop_code =
    Bytes.concat Bytes.empty
      [Program.to_bytecode [Jumpdest]; Program.push U256.zero; Program.to_bytecode [Jump]]
  in
  let ws = reserve_world_state ~recipient_code:loop_code () in
  let msg = make_message ~kind:Call ~gas:500L ~value:(mon_to_wei U256.(~$6)) () in
  let result, final_state = Evm.Host.call_from_eoa dummy_tx msg (make_tx_state ws) in
  expect_result_status Evmc.Result.StatusCode.Out_of_gas result ;
  Alcotest.check' u256 ~msg:"sender balance is rolled back"
    ~expected:(mon_to_wei U256.(~$15))
    ~actual:final_state.^(TransactionState.account sender).balance

let () =
  Alcotest.run "Host status codes"
    [ ( "CREATE code validation"
      , [ Alcotest.test_case "Oversized contract code returns Out_of_gas" `Quick
            test_create_oversized_code_returns_out_of_gas
        ; Alcotest.test_case "0xef-prefixed contract code returns Contract_validation_failure" `Quick
            test_create_ef_prefix_returns_contract_validation_failure ] )
    ; ( "Reserve balance violation"
      , [ Alcotest.test_case "Depth-0 CALL dipping into reserve returns Monad_reserve_balance_violation"
            `Quick test_call_reserve_balance_violation
        ; Alcotest.test_case "Depth-0 CREATE dipping into reserve returns Monad_reserve_balance_violation"
            `Quick test_create_reserve_balance_violation
        ; Alcotest.test_case "Failed depth-0 CALL preserves original Out_of_gas status" `Quick
            test_failed_call_keeps_original_error_on_reserve_dip ] ) ]
