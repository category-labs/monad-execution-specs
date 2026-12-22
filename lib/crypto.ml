(** Cryptographic functions.

    Bindings to external libraries (keccak, secp256k1, SHA-256, RIPEMD-160)
    and native implementations (BLAKE2b, BLAKE3). *)

open Numeric
open Byte_string

(** [keccak_256 bytes] computes the Keccak-256 digest of a byte array. *)
let keccak_256 (input : Bytes.t) : B32.t =
  let bytes = Digestif.KECCAK_256.(to_raw_string (digest_string input)) in
  (* Never fails as Keccak-256 is guaranteed to produce 32 bytes. *)
  Byte_string.B32.of_bytes_exn bytes

(** The Keccak-256 encoding of the empty byte array. *)
let keccak_256_empty = keccak_256 Bytes.empty

let secp256k1b = U256.(~$7)
let secp256k1p = U256.(~@"0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F")

(* YP (315) *)
let secp256k1n = U256.(~@"0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141")

let context = Libsecp256k1.External.Context.create ()

type signature = {r : U256.t; s : U256.t; y_parity : U8.t}

(* The spec only ever verifies signatures, so the signing-related components of YP appendix F are absent:
   YP (309), YP (310), YP (316), YP (319), YP (320), YP (325). *)

(** [ecrecover sign hash] recovers the address that signed a message from the signature [sign] and the signed
    hash [hash]. This is equivalent to ECDSARECOVER (YP (311)) followed by sender address extraction
    (YP (323)). *)
let ecrecover {r; s; y_parity} (msg_hash : B32.t) : B20.t option =
  Option.(
    let$ () = ensure U8.(y_parity = zero || y_parity = one) in
    let is_square =
      U256.(
        one
        = exp_mod
            (exp_mod r ~$3 ~modulo:secp256k1p + secp256k1b)
            ((secp256k1p - ~$1) / ~$2)
            ~modulo:secp256k1p )
    in
    let$ () = ensure is_square in
    Libsecp256k1.External.(
      let r = U256.to_repr r in
      let s = U256.to_repr s in
      let y_parity = U8.to_repr y_parity in
      let signature_i = function
        | i when i < 32 -> B32.(r.$(i))
        | i when i < 64 -> B32.(s.$(i - 32))
        | _ -> U8.Repr.(y_parity.$(0))
      in
      let$ signature =
        Result.to_option (Sign.read_recoverable context (Bigstring.init Sign.recoverable_bytes signature_i))
      in
      let$ result_bigstring =
        (msg_hash :> string)
        |> Bigstring.of_string
        |> Sign.recover context ~signature
        |> Result.to_option
        |> Option.map (Key.to_bytes ~compress:false context)
      in
      let public_key_i i = result_bigstring.{i + 1} in
      let public_key = Bytes.init 64 public_key_i in
      return (B20.of_bytes32_truncating (keccak_256 public_key)) ) )

(* YP (229) *)
let sha_256 (bs : Bytes.t) : B32.t = B32.of_bytes_exn Digestif.SHA256.(to_raw_string (digest_string bs))

(* YP (230) *)
let ripemd_160 (bs : Bytes.t) : B20.t = B20.of_bytes_exn Digestif.RMD160.(to_raw_string (digest_string bs))

(* For performance, blake2 uses native Uint64.t instead of the Zarith-backed U64.t. *)
(* RFC 7693 §2.1 *)
let blake2b_iv =
  [| 0x6A09E667F3BCC908L
   ; 0xBB67AE8584CAA73BL
   ; 0x3C6EF372FE94F82BL
   ; 0xA54FF53A5F1D36F1L
   ; 0x510E527FADE682D1L
   ; 0x9B05688C2B3E6C1FL
   ; 0x1F83D9ABFB41BD6BL
   ; 0x5BE0CD19137E2179L |]

(* RFC 7693 §2.7 *)
let blake2b_sigma =
  [| [|0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15|]
   ; [|14; 10; 4; 8; 9; 15; 13; 6; 1; 12; 0; 2; 11; 7; 5; 3|]
   ; [|11; 8; 12; 0; 5; 2; 15; 13; 10; 14; 3; 6; 7; 1; 9; 4|]
   ; [|7; 9; 3; 1; 13; 12; 11; 14; 2; 6; 5; 10; 4; 0; 15; 8|]
   ; [|9; 0; 5; 7; 2; 4; 10; 15; 14; 1; 11; 12; 6; 8; 3; 13|]
   ; [|2; 12; 6; 10; 0; 11; 8; 3; 4; 13; 7; 5; 15; 14; 1; 9|]
   ; [|12; 5; 1; 15; 14; 13; 4; 10; 0; 7; 6; 3; 9; 2; 8; 11|]
   ; [|13; 11; 7; 14; 12; 1; 3; 9; 5; 0; 15; 4; 8; 6; 2; 10|]
   ; [|6; 15; 14; 9; 11; 3; 0; 8; 12; 2; 13; 7; 1; 4; 10; 5|]
   ; [|10; 2; 8; 4; 7; 6; 1; 5; 15; 11; 9; 14; 3; 12; 13; 0|] |]

let rotr64 x (n : int) = Uint64.(logor (shift_right x n) (shift_left x Stdlib.(64 - n)))

(** [blake2f ~rounds ~h ~m ~t0 ~t1 ~final_block] computes [rounds] rounds of the
    BLAKE2b compression function F (RFC 7693 §3.2) and returns the updated hash state.
    Unfortunately, this is not exposed by any off-the-shelf library. *)
let blake2f ~rounds ~(h : Uint64.t Iarray.t) ~(m : Uint64.t Iarray.t) ~t0 ~t1 ~final_block =
  let open Uint64 in
  let ( .$() ) = Iarray.get in
  let v = Array.append (Iarray.to_array h) blake2b_iv in
  v.(12) <- logxor v.(12) t0 ;
  v.(13) <- logxor v.(13) t1 ;
  if final_block then v.(14) <- lognot v.(14) ;
  let g a b c d x y =
    v.(a) <- v.(a) + v.(b) + x ;
    v.(d) <- rotr64 (logxor v.(d) v.(a)) 32 ;
    v.(c) <- v.(c) + v.(d) ;
    v.(b) <- rotr64 (logxor v.(b) v.(c)) 24 ;
    v.(a) <- v.(a) + v.(b) + y ;
    v.(d) <- rotr64 (logxor v.(d) v.(a)) 16 ;
    v.(c) <- v.(c) + v.(d) ;
    v.(b) <- rotr64 (logxor v.(b) v.(c)) 63
  in
  for i = 0 to Stdlib.(rounds - 1) do
    let s = blake2b_sigma.(i mod 10) in
    g 0 4 8 12 m.$(s.(0)) m.$(s.(1)) ;
    g 1 5 9 13 m.$(s.(2)) m.$(s.(3)) ;
    g 2 6 10 14 m.$(s.(4)) m.$(s.(5)) ;
    g 3 7 11 15 m.$(s.(6)) m.$(s.(7)) ;
    g 0 5 10 15 m.$(s.(8)) m.$(s.(9)) ;
    g 1 6 11 12 m.$(s.(10)) m.$(s.(11)) ;
    g 2 7 8 13 m.$(s.(12)) m.$(s.(13)) ;
    g 3 4 9 14 m.$(s.(14)) m.$(s.(15))
  done ;
  Iarray.init 8 (fun i -> logxor (logxor h.$(i) v.(i)) v.(Stdlib.(i + 8)))

(** OCaml implementation of the BLAKE3 function based on the reference implementation
    {:https://github.com/BLAKE3-team/BLAKE3/blob/master/reference_impl/reference_impl.rs}.
    Only single-chunk inputs (up to 1024 bytes) are supported. *)
module Blake3 = struct
  let chunk_start = 0x01
  let chunk_end = 0x02
  let parent = 0x04
  let root = 0x08
  let keyed_hash = 0x10
  let derive_key_context = 0x20
  let derive_key_material = 0x40

  (* To keep Ocaml's 63-bit int within 32-bits. *)
  let mask32 = 0xFFFFFFFF

  (* Little-endian decoding of the 32-bit word at byte offset [i]. *)
  let word32_at (bs : Bytes.t) (i : int) =
    Char.code bs.[i]
    lor (Char.code bs.[i + 1] lsl 8)
    lor (Char.code bs.[i + 2] lsl 16)
    lor (Char.code bs.[i + 3] lsl 24)

  let b32_of_words (ws : int iarray) =
    B32.init (fun i -> Char.chr ((Iarray.get ws (i / 4) lsr (8 * (i mod 4))) land 0xFF))

  let iv_words : int iarray =
    [|0x6A09E667; 0xBB67AE85; 0x3C6EF372; 0xA54FF53A; 0x510E527F; 0x9B05688C; 0x1F83D9AB; 0x5BE0CD19|]

  let iv = b32_of_words iv_words

  let rotr32 x (n : int) = ((x lsr n) lor (x lsl (32 - n))) land mask32

  (* Pure functional mixing function G over 4 state words and 2 message words. *)
  let g a b c d x y =
    let a = (a + b + x) land mask32 in
    let d = rotr32 (d lxor a) 16 in
    let c = (c + d) land mask32 in
    let b = rotr32 (b lxor c) 12 in
    let a = (a + b + y) land mask32 in
    let d = rotr32 (d lxor a) 8 in
    let c = (c + d) land mask32 in
    let b = rotr32 (b lxor c) 7 in
    (a, b, c, d)

  let round
      (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15)
      (m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15) =
    (* Mix the columns. *)
    let v0, v4, v8, v12 = g v0 v4 v8 v12 m0 m1 in
    let v1, v5, v9, v13 = g v1 v5 v9 v13 m2 m3 in
    let v2, v6, v10, v14 = g v2 v6 v10 v14 m4 m5 in
    let v3, v7, v11, v15 = g v3 v7 v11 v15 m6 m7 in
    (* Mix the diagonals. *)
    let v0, v5, v10, v15 = g v0 v5 v10 v15 m8 m9 in
    let v1, v6, v11, v12 = g v1 v6 v11 v12 m10 m11 in
    let v2, v7, v8, v13 = g v2 v7 v8 v13 m12 m13 in
    let v3, v4, v9, v14 = g v3 v4 v9 v14 m14 m15 in
    (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15)

  let permute (m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15) =
    (m2, m6, m3, m10, m7, m0, m4, m13, m1, m11, m12, m5, m9, m14, m15, m8)

  (** Pure functional BLAKE3 compression function. *)
  let compress (cv : B32.t) (block : Bytes.t) ~(counter : int) ~(block_len : int) ~(flags : int) : B32.t =
    assert (Bytes.length block = 64) ;
    let cv_bytes = B32.to_bytes cv in
    let m0 =
      ( word32_at block 0
      , word32_at block 4
      , word32_at block 8
      , word32_at block 12
      , word32_at block 16
      , word32_at block 20
      , word32_at block 24
      , word32_at block 28
      , word32_at block 32
      , word32_at block 36
      , word32_at block 40
      , word32_at block 44
      , word32_at block 48
      , word32_at block 52
      , word32_at block 56
      , word32_at block 60 )
    in
    let v =
      ( word32_at cv_bytes 0
      , word32_at cv_bytes 4
      , word32_at cv_bytes 8
      , word32_at cv_bytes 12
      , word32_at cv_bytes 16
      , word32_at cv_bytes 20
      , word32_at cv_bytes 24
      , word32_at cv_bytes 28
      , Iarray.get iv_words 0
      , Iarray.get iv_words 1
      , Iarray.get iv_words 2
      , Iarray.get iv_words 3
      , counter land mask32
      , (counter lsr 32) land mask32
      , block_len
      , flags )
    in
    let v = round v m0 in
    let m1 = permute m0 in
    let v = round v m1 in
    let m2 = permute m1 in
    let v = round v m2 in
    let m3 = permute m2 in
    let v = round v m3 in
    let m4 = permute m3 in
    let v = round v m4 in
    let m5 = permute m4 in
    let v = round v m5 in
    let m6 = permute m5 in
    let v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15 = round v m6 in
    b32_of_words
      (Iarray.of_list
         [ v0 lxor v8
         ; v1 lxor v9
         ; v2 lxor v10
         ; v3 lxor v11
         ; v4 lxor v12
         ; v5 lxor v13
         ; v6 lxor v14
         ; v7 lxor v15 ] )

  (* Hash [input] as a single root chunk keyed by [key]: chunk counter and output counter are both zero,
     and the final block carries the [root] flag. *)
  let hash_single_chunk ~(key : B32.t) ~(base_flags : int) (input : Bytes.t) : B32.t =
    assert (Bytes.length input <= 1024) ;
    let number_of_blocks = max 1 ((Bytes.length input + 63) / 64) in
    List.init number_of_blocks Fun.id
    |> List.fold_left
         (fun cv i ->
           let last = i = number_of_blocks - 1 in
           let block = Bytes.sub_with_zero_padding input (i * 64) 64 in
           let block_len = if last then Bytes.length input - (i * 64) else 64 in
           let flags =
             base_flags
             lor (if i = 0 then chunk_start else 0)
             lor if last then chunk_end lor root else 0
           in
           compress cv block ~counter:0 ~block_len ~flags )
         key

  (** BLAKE3 of [input] in the basic unkeyed hash mode. *)
  let hash (input : Bytes.t) : B32.t = hash_single_chunk ~key:iv ~base_flags:0 input
end

module Secp = struct
  open Libsecp256k1.External
  type sk = Key.secret Key.t
  type pk = Key.public Key.t
  type signature = Sign.plain Sign.t

  let sk_of_bytes (sk : B32.t) : sk option =
    Result.to_option (Key.read_sk context (Bigstring.of_string (B32.to_bytes sk)))
  let sk_to_bytes (sk : sk) : B32.t =
    Bigstring.to_string (Key.to_bytes context ~compress:false sk) |> B32.of_bytes_exn

  let pk_of_bytes (pk : B33.t) : pk option =
    Result.to_option (Key.read_pk context (Bigstring.of_string (B33.to_bytes pk)))
  let pk_to_bytes (pk : pk) : B33.t =
    Bigstring.to_string (Key.to_bytes context ~compress:true pk) |> B33.of_bytes_exn

  let signature_of_bytes (signature : B64.t) : signature option =
    B64.to_bytes signature |> Bigstring.of_string |> Sign.read context |> Result.to_option
  let signature_to_bytes (signature : signature) : Bytes.t =
    Bigstring.to_string (Sign.to_bytes context signature)

  (* msg must be 1024 bytes or less, as we use Blake3.hash which hashes a single chunk. *)
  let sign (sk : sk) (msg : Bytes.t) : signature =
    let digest = Bigstring.of_string (B32.to_bytes (Blake3.hash msg)) in
    Sign.sign_exn context ~sk digest

  (* msg must be 1024 bytes or less, as we use Blake3.hash which hashes a single chunk. *)
  let verify (pk : pk) ~(msg : Bytes.t) ~(signature : signature) : bool =
    let digest = Bigstring.of_string (B32.to_bytes (Blake3.hash msg)) in
    Sign.verify_exn context ~pk ~msg:digest ~signature

  let gen_keypair (secret : B32.t) : pk * sk =
    let sk = Key.read_sk_exn context (Bigstring.of_string (B32.to_bytes secret)) in
    let pk = Key.neuterize_exn context sk in
    (pk, sk)

  let address_of_pubkey (pk : pk) : B20.t =
    let uncompressed = Key.to_bytes ~compress:false context pk in
    let public_key = Bytes.init 64 (fun i -> Bigstring.get uncompressed (i + 1)) in
    B20.of_bytes32_truncating (keccak_256 public_key)
end

module Bls = struct
  open Bls12_381_signature
  type nonrec sk = sk
  type pk = MinPk.pk
  type signature = MinPk.signature

  let sk_of_bytes (sk : B32.t) : sk option = sk_of_bytes_opt (Bytes.to_bytes (B32.to_bytes sk))
  let sk_to_bytes (sk : sk) : B32.t = sk_to_bytes sk |> Stdlib.Bytes.to_string |> B32.of_bytes_exn

  (* The representation for G1/G2 infinity. This is the byte 0xc0 (compression and infinity flags) followed
     by zeros. *)
  let pk_infinity = B48.init (fun i -> if i = 0 then '\xc0' else '\x00')
  let sig_infinity = B96.init (fun i -> if i = 0 then '\xc0' else '\x00')

  let pk_of_bytes (pk : B48.t) : pk option =
    (* The point at infinity is rejected. *)
    if B48.(pk = pk_infinity) then None else MinPk.pk_of_bytes_opt (Bytes.to_bytes (B48.to_bytes pk))
  let pk_to_bytes (pk : pk) : B48.t = MinPk.pk_to_bytes pk |> Stdlib.Bytes.to_string |> B48.of_bytes_exn

  let signature_of_bytes (signature : B96.t) : signature option =
    (* The point at infinity is rejected. *)
    if B96.(signature = sig_infinity) then None
    else MinPk.signature_of_bytes_opt (Bytes.to_bytes (B96.to_bytes signature))
  let signature_to_bytes (signature : signature) : Bytes.t =
    MinPk.signature_to_bytes signature |> Stdlib.Bytes.to_string

  let sign (sk : sk) (msg : Bytes.t) : signature =
    let msg = Bytes.to_bytes msg in
    MinPk.Pop.sign sk msg

  let verify (pk : pk) ~(msg : Bytes.t) ~(signature : signature) : bool =
    let msg = Bytes.to_bytes msg in
    MinPk.Pop.verify pk msg signature

  let gen_keypair (secret : B32.t) : pk * sk =
    let sk = generate_sk (Bytes.to_bytes (B32.to_bytes secret)) in
    let pk = MinPk.derive_pk sk in
    (pk, sk)

  let address_of_pubkey (pk : pk) : B20.t =
    Bls12_381.G1.of_compressed_bytes_exn (MinPk.pk_to_bytes pk)
    |> Bls12_381.G1.to_bytes
    |> Stdlib.Bytes.to_string
    |> keccak_256
    |> B20.of_bytes32_truncating
end
