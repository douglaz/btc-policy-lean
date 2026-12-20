import Node.Http
import Verifier.Bytes
import Lean.Data.Json

namespace Tests.NodeTest.Tls

open Lean
open Node

private def hex (value : Except String String) : IO ByteArray := do
  let some bytes := Verifier.hexDecode (← IO.ofExcept value) | throw (IO.userError "F74 vector: invalid hex")
  return bytes

/-- The vector file, with the TLS identity of its member 0 under its manifest hash, coordinator
    key and member keys. -/
def identity (file : String) : IO (Json × Http.Tls) := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let members ← IO.ofExcept (json.getObjValAs? (Array Json) "members")
  let mut keys := ByteArray.empty
  for member in members do
    keys := keys ++ (← hex (member.getObjValAs? String "pubkey"))
  let coordinator ← IO.ofExcept (json.getObjVal? "coordinator")
  let .ok channel ← Secret.loadKey (← hex ((members[0]?.getD Json.null).getObjValAs? String "scalar"))
    | throw (IO.userError "F74 vector: channel key refused")
  let some tls ← Http.Tls.create channel (← hex (json.getObjValAs? String "manifest_hash"))
      (← hex (coordinator.getObjValAs? String "pubkey")) keys
    | throw (IO.userError "F74 vector: TLS identity refused")
  return (json, tls)

/-- Each vector certificate proves what the profile says it proves. -/
def vectors (file : String) : IO UInt32 := do
  let (json, tls) ← identity file
  let cases ← IO.ofExcept (json.getObjValAs? (Array Json) "cases")
  for case in cases do
    let name ← IO.ofExcept (case.getObjValAs? String "name")
    let expected ← IO.ofExcept (case.getObjValAs? Nat "class")
    let found ← tls.classify (← hex (case.getObjValAs? String "certificate"))
    unless found.toNat == expected do
      throw (IO.userError s!"F74 vector {name}: class {found}, expected {expected}")
  IO.println s!"F74 certificate vectors: {cases.size} classed"
  return 0

end Tests.NodeTest.Tls
