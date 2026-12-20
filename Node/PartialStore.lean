import Node.Channel
import Node.BackendJson
import Verifier.ParentPresence
import Verifier.Sighash

namespace Node.PartialStore

open Verifier

structure Message where
  commitment : Nat
  wallet : ByteArray
  txid : Nat
  input : Nat
  signer : Nat
  sighash : Nat
  userHash : ByteArray
  der : ByteArray

private def schema (bound : Nat) : List (String × Wire.FieldKind) :=
  [("commitment_id", .string 64), ("wallet_id", .string 64), ("txid", .string 64),
   ("input", .uint (2^32)), ("signer_node_id", .uint (2^16)), ("sighash_type", .uint (2^32)),
   ("spend_purpose", .string 6), ("user_sig_hash", .string 64), ("partial_sig", .string bound)]

private def withHex (body : @& ByteArray) (value : Wire.Field) (size : Option Nat)
    (use : ByteArray → IO (Option α)) : IO (Option α) :=
  Secret.withBytes (value.bytes body) fun raw => do
    unless Envelope.lowerHex raw && size.all (fun n => raw.size == 2*n) do return none
    -- An oversized valid hexadecimal signature is still well-formed JSON.
    if raw.size > 144 then use .empty
    else Secret.withBytes (Envelope.decodeHex raw) use

def withMessage (body : ByteArray) (use : Message → IO α) (revision := 5) : IO (Option α) := do
  let padding := if revision == 5 then some (Framing.partialLength, none) else none
  let .ok values := Wire.fields body (schema body.size) padding | return none
  let #[commit, wallet, txid, .uint input, .uint signer, .uint sighash, purpose, hash, signature] :=
    values | return none
  unless purpose.matches body "spend" || purpose.matches body "escape" do return none
  withHex body commit (some 32) fun commit =>
    withHex body wallet (some 32) fun wallet =>
      withHex body txid (some 32) fun txid =>
        withHex body hash (some 32) fun hash =>
          withHex body signature none fun der => some <$>
            use ⟨Verifier.Encoding.bigValue commit, wallet, Verifier.Encoding.bigValue txid, input, signer, sighash, hash, der⟩

def serialize (msg : Message) (escape : Bool) (revision : Nat) (derSize := msg.der.size) :
    ByteArray := Id.run do
  let purpose := if escape then "escape" else "spend"
  let head := ("{" ++ s!"\"commitment_id\":\"{BackendJson.display msg.commitment}\"," ++
    s!"\"wallet_id\":\"{hexEncode msg.wallet}\",\"txid\":\"{BackendJson.display msg.txid}\"," ++
    s!"\"input\":{msg.input},\"signer_node_id\":{msg.signer},\"sighash_type\":{msg.sighash},").toUTF8
  let purposeField := s!"\"spend_purpose\":\"{purpose}\","
  let userHashField := s!"\"user_sig_hash\":\"{hexEncode msg.userHash}\","
  let fields := ((if revision == 5 then purposeField ++ userHashField else userHashField ++ purposeField) ++
    "\"partial_sig\":\"").toUTF8
  let start := head.size + fields.size
  let stop := start + derSize * 2 + 2
  let length := if revision == 5 then Framing.partialLength else stop
  if stop > length then return .empty
  let mut bytes := head.copySlice 0 (Secret.buffer length) 0 head.size
  bytes := fields.copySlice 0 bytes head.size fields.size
  let alphabet := "0123456789abcdef".toUTF8
  for index in [:derSize] do
    let value := Secret.byteAt msg.der index
    bytes := Secret.put bytes (start + index * 2) (Secret.byteAt alphabet (value >>> 4).toNat)
    bytes := Secret.put bytes (start + index * 2 + 1) (Secret.byteAt alphabet (value &&& 15).toNat)
  bytes := Secret.put bytes (stop - 2) 34
  bytes := Secret.put bytes (stop - 1) 125
  for offset in [stop:length] do bytes := Secret.put bytes offset 32
  return bytes

end Node.PartialStore
