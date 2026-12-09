(** Definitions for Monad-specific types. *)

open Numeric
open Byte_string

module Revision = struct
  (** Monad revisions, defining the set of features that are active on chain. *)

  type t =
    [ `Zero
    | `One
    | `Two
    | `Three
    | `Four
    | `Five
    | `Six
    | `Seven
    | `Eight
    | `Nine  (** Defined in {{:https://github.com/monad-crypto/MIPs/blob/main/MIPs/MIP-6.md}MIP-6} *)
    | `Ten
    | `Next ]
  [@@deriving eq]
  let all_revisions : t list =
    [`Zero; `One; `Two; `Three; `Four; `Five; `Six; `Seven; `Eight; `Nine; `Ten; `Next]

  let to_string : t -> string = function
    | `Zero -> "MONAD_ZERO"
    | `One -> "MONAD_ONE"
    | `Two -> "MONAD_TWO"
    | `Three -> "MONAD_THREE"
    | `Four -> "MONAD_FOUR"
    | `Five -> "MONAD_FIVE"
    | `Six -> "MONAD_SIX"
    | `Seven -> "MONAD_SEVEN"
    | `Eight -> "MONAD_EIGHT"
    | `Nine -> "MONAD_NINE"
    | `Ten -> "MONAD_TEN"
    | `Next -> "MONAD_NEXT"
  let to_yojson (rev : t) : Yojson.Safe.t = `String (to_string rev)

  let of_string = function
    | "MONAD_ZERO" -> Some `Zero
    | "MONAD_ONE" -> Some `One
    | "MONAD_TWO" -> Some `Two
    | "MONAD_THREE" -> Some `Three
    | "MONAD_FOUR" -> Some `Four
    | "MONAD_FIVE" -> Some `Five
    | "MONAD_SIX" -> Some `Six
    | "MONAD_SEVEN" -> Some `Seven
    | "MONAD_EIGHT" -> Some `Eight
    | "MONAD_NINE" -> Some `Nine
    | "MONAD_TEN" -> Some `Ten
    | "MONAD_NEXT" -> Some `Next
    | _ -> None
  let of_yojson (json : Yojson.Safe.t) : (t, string) result =
    match json with
    | `String str -> ( match of_string str with Some rev -> Ok rev | None -> Error "Revision.t" )
    | _ -> Error "Revision.t"

  (** The monad revisions supported by the current version of the spec. By design, the spec only supports
      two revisions at a time. *)
  type active = [`Nine | `Ten]

  let is_active (rev : t) : active option = match rev with #active as rev -> Some rev | _ -> None
  let all_active_revisions : active list = List.filter_map is_active all_revisions

  let ( = ) = equal
  let ( <> ) x y = not (equal x y)
end

module type PARAMS = sig
  val chain_id : Uint.t (* β *)
  val revision : Revision.active
end

module Devnet = struct
  let chain_id = Uint.(~$20_143)

  let timestamp_to_revision (_timestamp : U256.t) : Revision.t = `Next
end

module Testnet = struct
  let chain_id = Uint.(~$10_143)

  let timestamp_to_revision (timestamp : U256.t) : Revision.t =
    if U256.(timestamp >= ~$1786545000) then (* 2026-08-12T14:30:00.000Z *)
      `Ten
    else if U256.(timestamp >= ~$1773153000) then (* 2026-03-10T14:30:00.000Z *)
      `Nine
    else if U256.(timestamp >= ~$1763562600) then (* 2025-11-19T14:30:00.000Z *)
      `Eight
    else if U256.(timestamp >= ~$1762353000) then (* 2025-11-05T14:30:00.000Z *)
      `Seven
    else if U256.(timestamp >= ~$1761917400) then (* 2025-10-31T13:30:00.000Z *)
      `Six
    else if U256.(timestamp >= ~$1761658200) then (* 2025-10-28T13:30:00.000Z *)
      `Five
    else if U256.(timestamp >= ~$1760448600) then (* 2025-10-14T13:30:00.000Z *)
      `Four
    else if U256.(timestamp >= ~$1755005400) then (* 2025-08-12T13:30:00.000Z *)
      `Three
    else if U256.(timestamp >= ~$1741978800) then (* 2025-03-14T19:00:00.000Z *)
      `Two
    else if U256.(timestamp >= ~$1739559600) then (* 2025-02-14T19:00:00.000Z *)
      `One
    else `Zero
end

module Mainnet = struct
  (* Obsoletes YP (5) *)
  let chain_id = Uint.(~$143)

  let timestamp_to_revision (timestamp : U256.t) : Revision.t =
    if U256.(timestamp >= ~$1788359400) then (* 2026-09-02T14:30:00.000Z *)
      `Ten
    else if U256.(timestamp >= ~$1773930600) then (* 2026-03-19T14:30:00.000Z *)
      `Nine
    else if U256.(timestamp >= ~$1763649000) then (* 2025-11-20T14:30:00.000Z *)
      `Eight
    else if U256.(timestamp >= ~$1762525800) then (* 2025-11-07T14:30:00.000Z *)
      `Seven
    else if U256.(timestamp >= ~$1762266600) then (* 2025-11-04T14:30:00.000Z *)
      `Six
    else if U256.(timestamp >= ~$1755091800) then (* 2025-08-13T13:30:00.000Z *)
      `Three
    else `Two
end

let wei_per_mon = U256.(~$1_000_000_000_000_000_000)
let mon_to_wei mon = U256.(mon * wei_per_mon)

(** Privileged sender address for Monad system transactions. *)
let system_sender = B20.of_hex_string "0x6f49a8F621353f12378d0046E7d7e4b9B249DC9e"

module Constants = struct
  (** Maximum size in bytes of a deployed smart contract. Monad §TODO: maximum contract code size is larger than
      Ethereum. *)
  let max_code_size = 128 * 1024

  (** Maximum size in bytes of the initcode for contract creation. *)
  let max_init_code_size = 2 * max_code_size
end

(** Monad accounts share the Ethereum account type.
    Storage commitment can be different depending on the revision (MONAD_TEN uses MIP-8). *)
module Account = struct
  open Byte_string
  include Ethereum.Account

  let storage_root (storage : Ethereum.Storage.t) =
    (* Unlike in the Yellow Paper, accounts contain their entire storage. The relationship in YP (7) is used
       here in reverse to calculate the storage root from the storage KV pairs. *)
    let mpt =
      storage
      |> Ethereum.Storage.to_seq
      |> Seq.map (fun (k, v) ->
          (* YP (8), YP (9) *)
          let k = B32.to_bytes (Crypto.keccak_256 (B32.to_bytes k)) in
          let v = Rlp.encode U256.(to_rlp (of_repr v)) in
          (k, v) )
      |> Mpt.of_seq
    in
    mpt.root_hash

  let to_rlp_with_storage_root storage_root {nonce; balance; code; _} =
    let code_hash = Crypto.keccak_256 code in
    Rlp.List [U64.to_rlp nonce; U256.to_rlp balance; Rlp.of_bytes32 storage_root; Rlp.of_bytes32 code_hash]

  (** [page_storage_root storage] computes the MIP-8 storage root of the account storage [storage].
      MPT commits to [(page_index_i, page_commit(page_i))] pairs, where [page_commit] is the ISMC page
      commitment. *)
  let page_storage_root (storage : Ethereum.Storage.t) =
    let pages =
      Seq.fold_left
        (fun pages (slot, value) ->
          if B32.(value = zeros) then pages
          else
            let entry = (Ismc.Page.offset_of_slot slot, value) in
            U256.Map.update (Ismc.Page.index_of_slot slot)
              (fun entries -> Some (entry :: Option.value entries ~default:[]))
              pages )
        U256.Map.empty (Ethereum.Storage.to_seq storage)
    in
    let mpt =
      U256.Map.to_seq pages
      |> Seq.map (fun (index, entries) ->
          let k = B32.to_bytes (Crypto.keccak_256 (B32.to_bytes (U256.to_repr index))) in
          let v = Rlp.encode (Rlp.of_bytes32 (Ismc.page_commitment entries)) in
          (k, v) )
      |> Mpt.of_seq
    in
    mpt.root_hash

  (** [to_rlp revision acc] returns the RLP encoding of the account [acc], with the storage commitment scheme
      selected by [revision]. *)
  let to_rlp (revision : Revision.active) (acc : t) =
    let storage_root =
      match revision with `Nine -> storage_root acc.storage | `Ten -> page_storage_root acc.storage
    in
    to_rlp_with_storage_root storage_root acc
end
