import Verifier.Reader

namespace Verifier

inductive RequestArm where
  | spend (primary escape : String)
  | refresh (psbt : String)

inductive RequestError where
  | file (reason : ReadError)
  | json (reason : StrictJson.Error)
  | schema
  | memberType
  | walletIdForm
  | walletIdMismatch
  deriving Repr

def RequestError.code : RequestError → String
  | .file .missing => "missing"
  | .file .inaccessible => "inaccessible"
  | .file .notRegular => "not-regular"
  | .file .oversized => "oversized"
  | .file .invalidUtf8 => "invalid-utf8"
  | .json .duplicateMember => "duplicate-member"
  | .json .trailingData => "json-trailing-data"
  | .json .depth => "json-depth"
  | .json _ => "json"
  | .schema => "schema"
  | .memberType => "member-type"
  | .walletIdForm => "wallet-id-form"
  | .walletIdMismatch => "wallet-id-mismatch"

private def requestIO (action : IO α) : ExceptT RequestError IO α := do
  match ← action.toBaseIO with
  | .ok value => return value
  | .error (.noFileOrDirectory ..) => throw (.file .missing)
  | .error _ => throw (.file .inaccessible)

private def readRequestText (path : System.FilePath) : ExceptT RequestError IO String := do
  -- `OPR-35` lets a group carry 64 MiB of previous transactions, and base64 adds a third.
  let limit := 96 * 1024 * 1024
  let metadata ← requestIO path.metadata
  unless metadata.type == .file do throw (.file .notRegular)
  if metadata.byteSize.toNat > limit then throw (.file .oversized)
  let handle ← requestIO (IO.FS.Handle.mk path .read)
  let mut bytes := ByteArray.empty
  repeat
    let chunk ← requestIO (handle.read (min (1024 * 1024) (limit + 1 - bytes.size)).toUSize)
    if bytes.size + chunk.size > limit then throw (.file .oversized)
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  let some text := String.fromUTF8? bytes | throw (.file .invalidUtf8)
  return text

private def stringMember (members : Array (String × StrictJson.Value)) (name : String) :
    Except RequestError String := do
  let some (_, .string value) := members.find? (·.1 == name) | throw .memberType
  return value

/-- `D-V2-1`/`D-V2-2`: one Escape, no fee rungs and no claw-back arm. -/
private def requestFields : String → Option (Array String)
  | "spend" => some #["wallet_id", "spend", "escape"]
  | "refresh" => some #["wallet_id", "refresh"]
  | _ => none

def parseRequest (sealedId : ByteArray) (text : String) : Except RequestError RequestArm := do
  let root ← (StrictJson.parseRequest text).mapError RequestError.json
  let .object entries := root | throw .schema
  let #[(arm, payload)] := entries | throw .schema
  let some fields := requestFields arm | throw .schema
  let .object members := payload | throw .memberType
  unless members.size == fields.size && members.all (fun (name, _) => fields.contains name) do
    throw .schema
  let hint ← stringMember members "wallet_id"
  let group ← match arm with
    | "spend" => pure (.spend (← stringMember members "spend") (← stringMember members "escape"))
    | _ => pure (.refresh (← stringMember members "refresh"))
  unless hint.utf8ByteSize == 64 &&
      hint.toUTF8.data.all (fun b => (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)) do
    throw .walletIdForm
  unless hexDecode hint == some sealedId do throw .walletIdMismatch
  return group

def readRequest (sealedId : ByteArray) (path : System.FilePath) :
    IO (Except RequestError RequestArm) :=
  (do
    let text ← readRequestText path
    ExceptT.mk (pure (parseRequest sealedId text)) : ExceptT RequestError IO RequestArm).run

private def base64Digit (b : UInt8) : Option UInt8 :=
  if 65 ≤ b && b ≤ 90 then some (b - 65)
  else if 97 ≤ b && b ≤ 122 then some (b - 71)
  else if 48 ≤ b && b ≤ 57 then some (b + 4)
  else if b == 43 then some 62
  else if b == 47 then some 63
  else none

/-- Decode canonical standard base64. The final sextet's unused bits must be zero. -/
def decodePsbtBase64 (text : String) : Option ByteArray := do
  let bytes := text.toUTF8
  unless bytes.size % 4 == 0 do failure
  let mut decoded := ByteArray.empty
  for i in [0:bytes.size:4] do
    let a ← base64Digit (← (bytes[i]? : Option UInt8))
    let b ← base64Digit (← (bytes[i+1]? : Option UInt8))
    let c ← (bytes[i+2]? : Option UInt8)
    let d ← (bytes[i+3]? : Option UInt8)
    let final := i + 4 == bytes.size
    decoded := decoded.push ((a <<< 2) ||| (b >>> 4))
    if c == 61 then
      unless final && d == 61 && b &&& 15 == 0 do failure
    else
      let c ← base64Digit c
      decoded := decoded.push ((b <<< 4) ||| (c >>> 2))
      if d == 61 then
        unless final && c &&& 3 == 0 do failure
      else
        let d ← base64Digit d
        decoded := decoded.push ((c <<< 6) ||| d)
  return decoded

end Verifier
