(* MIP-7: EXTENSION opcode. *)

open Test_utils.Utils
open Monad_lib
open Byte_string
open Alcotest

module Next = Test_utils.Utils.Make (Monad_next)
module Ten = Test_utils.Utils.Make (Monad_ten)

let run_next ~status hex =
  fst
    (Next.test_message ~check_result:(expect_result_status status)
       (Next.bytecode_to_call_message Bytes.(~@hex)) )

let check_halt ~status hex =
  let result = run_next ~status hex in
  check' int64 ~msg:"All gas is consumed" ~expected:0L ~actual:result.gas_left

let tests_decoding =
  [ test_case "Trailing EXTENSION halts exceptionally" `Quick (fun () ->
        check_halt ~status:Undefined_instruction "ae" ;
        check_halt ~status:Undefined_instruction "5fae" (* PUSH0; EXTENSION *) )
  ; test_case "Excluded selectors halt exceptionally" `Quick (fun () ->
        List.iter
          (fun selector -> check_halt ~status:Undefined_instruction ("ae" ^ selector))
          ["5b"; "60"; "6f"; "7f"] )
  ; test_case "Unassigned selectors behave as INVALID" `Quick (fun () ->
        List.iter
          (fun selector -> check_halt ~status:Invalid_instruction ("ae" ^ selector))
          ["00"; "02"; "5a"; "80"; "ff"] )
  ; test_case "Inactive before MONAD_NEXT" `Quick (fun () ->
        let msg = Ten.bytecode_to_call_message Bytes.(~@"ae00") in
        ignore (Ten.test_message ~check_result:(expect_result_status Undefined_instruction) msg) ) ]

let tests_jumpdest =
  [ test_case "A JUMPDEST selector remains a valid jump destination" `Quick (fun () ->
        (* PUSH1 4; JUMP; EXTENSION; JUMPDEST; STOP *)
        ignore (run_next ~status:Success "600456ae5b00") )
  ; test_case "A PUSH selector still skips its immediate in JUMPDEST analysis" `Quick (fun () ->
        (* PUSH1 5; JUMP; EXTENSION; PUSH1; JUMPDEST; STOP *)
        ignore (run_next ~status:Bad_jump_destination "600556ae605b00") ) ]

let () = run "MIP-7: EXTENSION opcode" [("Decoding", tests_decoding); ("JUMPDEST analysis", tests_jumpdest)]
