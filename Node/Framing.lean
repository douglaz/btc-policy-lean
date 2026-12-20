import Node.TaggedHash
import S25Core.Ingress
import Verifier.Encoding

namespace Node.Framing

open Secret (buffer byteAt put)
open Verifier.Encoding

def outerOverhead : Nat := 511
def partialLength : Nat := 562

def maxPayload (bound : Nat) : Nat :=
  3 * ((bound - outerOverhead) / 4)

def outerLength (payloadLength : Nat) : Nat :=
  outerOverhead + 4 * ((payloadLength + 2) / 3)

def padLength (spend : Bool) (shapeLength : Nat) : Nat :=
  shapeLength + if spend then 912 else 528

private def isSpend : S25.Request → Bool
  | .spend _ => true
  | .refresh _ => false

theorem padLength_agrees (request : S25.Request) :
    padLength (isSpend request) request.auth.shapeBytes = request.padLength := by
  cases request <;> rfl

theorem outerLength_agrees (request : S25.Request) :
    outerLength (padLength (isSpend request) request.auth.shapeBytes) = request.wireLength := by
  rw [padLength_agrees]
  rfl

theorem fit_agrees (cfg : S25.Config) (request : S25.Request) :
    decide (padLength (isSpend request) request.auth.shapeBytes ≤ maxPayload cfg.policy.maxMessage) =
      request.fits cfg := by
  rw [padLength_agrees]
  rfl

theorem padded_frame_fits (bound payload : Nat) (outerFits : outerOverhead ≤ bound) :
    outerLength payload ≤ bound ↔ payload ≤ maxPayload bound := by
  simp only [outerLength, maxPayload] at *
  omega

theorem partial_wire_length : outerLength partialLength = 1263 := by decide

theorem default_payload_limit : maxPayload 1048576 = 786048 := by decide

inductive Part where
  | literal (bytes : ByteArray)
  | escaped (bytes : ByteArray)

def Part.text (text : String) : Part := .literal text.toUTF8

private def escapeWidth (byte : UInt8) : Nat :=
  if byte < 32 then 6 else if byte == 34 || byte == 92 then 2 else 1

def Part.size : Part → Nat
  | .literal bytes => bytes.size
  | .escaped bytes => Id.run do
    let mut size := 0
    for i in [:bytes.size] do
      size := size + escapeWidth (byteAt bytes i)
    return size

def compactLength (parts : List Part) : Nat :=
  parts.foldl (fun count part => count + part.size) 0

private def hexDigit (digit : UInt8) : UInt8 :=
  if digit < 10 then digit + 48 else digit + 87

private def writeEscaped (bytes : @& ByteArray) (offset : Nat) (out : ByteArray) : ByteArray := Id.run do
  let mut out := out
  let mut offset := offset
  for i in [:bytes.size] do
    let byte := byteAt bytes i
    if byte < 32 then
      out := put out offset 92
      out := put out (offset + 1) 117
      out := put out (offset + 2) 48
      out := put out (offset + 3) 48
      out := put out (offset + 4) (hexDigit (byte >>> 4))
      out := put out (offset + 5) (hexDigit (byte &&& 15))
    else if byte == 34 || byte == 92 then
      out := put out offset 92
      out := put out (offset + 1) byte
    else
      out := put out offset byte
    offset := offset + escapeWidth byte
  return out

/-- The caller checks the length budget before rendering. All sensitive parts are
    copied directly to the one final-capacity buffer, which the caller owns. -/
def render (parts : List Part) (size : Nat) : Option ByteArray := do
  let compact := compactLength parts
  guard (compact ≤ size)
  return Id.run do
    let mut out := buffer size
    let mut offset := 0
    for part in parts do
      out := match part with
        | .literal bytes => bytes.copySlice 0 out offset bytes.size
        | .escaped bytes => writeEscaped bytes offset out
      offset := offset + part.size
    for i in [offset:size] do out := put out i 32
    return out

/-- Used only with buffers already bounded by the caller. -/
def isCanonical (parts : List Part) (size : Nat) (raw : @& ByteArray) : BaseIO Bool := do
  if raw.size != size then return false
  let some canonical := render parts size | return false
  -- Branch on the comparison before wiping. A pure return under `finally`
  -- can be compiled so that the comparison runs after the wipe.
  if Secret.equalBytes canonical raw then
    Secret.wipe canonical
    return true
  Secret.wipe canonical
  return false

structure Request where
  primary : ByteArray
  escape : Option ByteArray
  pin : ByteArray
  nonce : ByteArray
  signature : ByteArray
  expiry : Nat
  policyVersion : Nat

def Request.parts (req : Request) (shapeOnly : Bool) : List Part :=
  let variant := if req.escape.isSome then "spend" else "refresh"
  let hide := fun bytes => if shapeOnly then .empty else bytes
  let first : List Part := [.text ("{\"" ++ variant ++ "\":{\"" ++ variant ++ "\":\""), .literal req.primary]
  let pair : List Part := match req.escape with
    | none => []
    | some escape => [.text "\",\"escape\":\"", .literal escape,
        .text "\",\"pin\":\"", .escaped (hide req.pin)]
  first ++ pair ++ [.text "\",\"nonce\":\"", .escaped (hide req.nonce),
    .text s!"\",\"expiry\":{req.expiry},\"policy_version\":{req.policyVersion},\"coord_sig\":\"",
    .literal (hide req.signature), .text "\"}}"]

def Request.shapeLength (req : Request) : Nat :=
  compactLength (req.parts true)

def Request.padLength (req : Request) : Nat :=
  Framing.padLength req.escape.isSome req.shapeLength

def Request.padded (req : Request) (bound : Nat) : Option ByteArray := do
  let size := req.padLength
  guard (size ≤ maxPayload bound)
  render (req.parts false) size

private def Request.authParts (req : Request) (walletId : ByteArray) : List ByteArray :=
  let tag : UInt8 := if req.escape.isSome then 1 else 2
  let var := fun (bytes : ByteArray) => [le 4 bytes.size, bytes]
  let pair := match req.escape with
    | none => []
    | some escape => var escape ++ var req.pin
  [walletId, le 4 wireRevision, ⟨#[tag]⟩] ++ var req.primary ++ pair ++ var req.nonce ++
    [le 8 req.expiry, le 4 req.policyVersion]

def Request.withAuthDigest (req : Request) (walletId : ByteArray)
    (use : ByteArray → IO α) : IO α := do
  let parts := (req.authParts walletId).map Part.literal
  let some message := render parts (compactLength parts) | throw (IO.userError "authentication preimage length")
  Secret.withBytes message fun message =>
    TaggedHash.withTaggedHash "btc-policy/coord-request/v0" message use

end Node.Framing
