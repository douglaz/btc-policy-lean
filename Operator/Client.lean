import Operator.Inventory
import Node.Poison
import Node.Toml

/-! The kit's link to the guardians: plaintext on a loopback federation, TLS 1.3 with both ends
    authenticated on a routable one. A request goes to a member only after its certificate
    proved the sealed channel key at that member's position. -/

namespace Operator

open Verifier

structure Net where
  vault : Sealed
  linker : Node.Http.Linker
  /-- The bearer credential that reads one member, where the kit holds one. -/
  bearers : Nat → Option String := fun _ => none

/-- With the coordinator key the kit holds a certificate bound to it, which authorizes
    `/sign` and the reads. Without it the certificate is bound to nothing, and a read needs
    the guardian's bearer credential. -/
def Net.open (vault : Sealed) (key : Option Node.Secret.Key)
    (bearers : Nat → Option String := fun _ => none) : Run Net := do
  let guard ← Node.Poison.create false false (pure true)
  unless vault.routable do return { vault, linker := guard.linker, bearers }
  let members ← vault.nodes.foldlM (fun keys node => do
    return keys ++ (← hexBytes node.channelPubkey 33 "channel key")) ByteArray.empty
  let coordinator ← hexBytes vault.manifest.coordinatorAuthPubkey 33 "coordinator key"
  let tls ← match key with
    | some key => Node.Http.Tls.create key vault.vault.manifestHash coordinator members (coordinatorBound := true)
    | none => Node.Http.Tls.unbound .empty vault.vault.manifestHash coordinator members
  let tls ← need tls "the TLS identity could not be created"
  return { vault, linker := guard.linker (some tls), bearers }

/-- One request to one member over its first endpoint that answers, and whether the member may have
    received it (`OPR-49`): it has not while every connect failed. No answer is a member that could
    not be reached, did not prove its sealed key or was lost before its reply was complete. -/
def Net.offer (net : Net) (index : Nat) (method path : String) (body : ByteArray := .empty)
    (millis := 10000) : BaseIO (Bool × Option (Nat × ByteArray)) := do
  let some node := item? net.vault.nodes index | return (false, none)
  let proof : Node.Http.Proof := if net.vault.routable then .member index else .plain
  let mut delivered := false
  for endpoint in node.endpoints do
    let some link ← Node.Http.connectLink net.linker endpoint millis proof | continue
    delivered := true
    let length := if method == "GET" then "" else
      s!"Content-Type: application/json\r\nContent-Length: {body.size}\r\n"
    let authorization := match net.bearers index with
      | some credential => s!"Authorization: Bearer {credential}\r\n"
      | none => ""
    let head := s!"{method} {path} HTTP/1.1\r\nHost: {endpoint}\r\n{authorization}{length}Connection: close\r\n\r\n"
    let reply ← (Node.Http.roundTrip link head.toUTF8 body 1048576).run.toBaseIO
    link.close
    if let .ok (.ok answer) := reply then return (true, some answer)
  return (delivered, none)

/-- A read surface of one member as JSON, or why it has none. -/
def Net.read (net : Net) (index : Nat) (path : String) : BaseIO (Except String StrictJson.Value) := do
  let (_, some (status, body)) ← net.offer index "GET" path | return .error "unreachable"
  unless status == 200 do return .error s!"HTTP {status}"
  let some text := String.fromUTF8? body | return .error "unreadable reply"
  match StrictJson.parse text with
  | .ok value => return .ok value
  | .error _ => return .error "unreadable reply"

/-- A node-local number the sealed templates state, such as the commitment age. -/
def Sealed.localNumber (vault : Sealed) (name : String) : Run Nat := do
  let bytes ← readArtifact s!"{vault.directory}/node-0.toml" "node-0.toml"
  let doc ← need (Node.Toml.parse bytes).toOption "node-0.toml does not parse"
  let stated : Option Node.Toml.Value := (doc.top.find? (·.1 == name)).map (·.2)
  match stated with
  | some (Node.Toml.Value.number value) => return value.toNat
  | _ => throw s!"node-0.toml does not state {name}"

end Operator
