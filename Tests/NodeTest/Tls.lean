import Node.Http
import Node.Poison
import Verifier.SocketAddress
import Verifier.Bytes
import Lean.Data.Json
import Node.S25.Operator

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

/-- One dial of `endpoint` that expects member 0, and whether it authenticated. The caller's
    certificate is member 0's too. -/
def dial (file endpoint : String) : IO UInt32 := do
  let (_, tls) ← identity file
  let some address := Verifier.SocketAddress.parse endpoint | throw (IO.userError "invalid dial endpoint")
  let guard ← Poison.create false false (pure true)
  let link ← (guard.linker (some tls)) ⟨address.host, address.port.toUInt16, .member 0⟩ 5000
  if let some link := link then link.close
  IO.println (if link.isSome then "authenticated" else "refused")
  return 0

/-- `API-26`: the member an endpoint's host name gives a share to, after the lookup at startup and after
    each of two dials. Neither dial reaches anyone. A line of input, the address asked about, starts each step. -/
def names (file endpoint : String) : IO UInt32 := do
  let (_, tls) ← identity file
  let some peer := Verifier.SocketAddress.parse endpoint | throw (IO.userError "invalid endpoint")
  let book ← Share.Book.create [(3, [endpoint])]
  let link := (← Poison.create false false (pure true)).linker (some tls) book
  let input ← IO.getStdin
  let told := do
    let source := (← input.getLine).trimAscii.toString
    let mut known ← book.claims source
    -- Only the startup lookup runs beside this thread.
    for _ in [:100] do
      if known.isEmpty then
        IO.sleep 50
        known ← book.claims source
    IO.println s!"{known}"
    (← IO.getStdout).flush
  book.lookup
  told
  for _ in [:2] do
    discard <| input.getLine
    discard <| link ⟨peer.host, peer.port.toUInt16, .member 0⟩ 5000
    told
  return 0

/-- `WIR-42`: the node's three escape-operator proofs from the published values, byte for byte. -/
def escapeVectors (file : String) : IO UInt32 := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let block ← IO.ofExcept (json.getObjVal? "escape_operator")
  let text := fun (key : String) => IO.ofExcept (block.getObjValAs? String key)
  let credential ← hex (block.getObjValAs? String "credential")
  let transcript : S25Operator.Transcript := {
    wallet := ← text "wallet_id", recipient := ← IO.ofExcept (block.getObjValAs? Nat "recipient")
    txid := ← text "txid", challenge := (← text "challenge").toUTF8, answer := (← text "answer").toUTF8 }
  let proofs ← IO.ofExcept (block.getObjVal? "proofs")
  for role in [S25Operator.Role.listener, .node, .receipt] do
    let expected ← IO.ofExcept (proofs.getObjValAs? String role.label)
    unless (← transcript.mac role credential) == expected.toUTF8 do
      throw (IO.userError s!"escape operator vector: the {role.label} proof differs")
  IO.println "escape operator vectors: the listener, node and receipt proofs reproduced"
  return 0

end Tests.NodeTest.Tls
