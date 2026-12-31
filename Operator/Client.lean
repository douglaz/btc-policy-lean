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
  /-- The bearer credential that reads one member of a routable vault, where the kit holds one. Its owner wipes it. -/
  bearers : Nat → Option ByteArray := fun _ => none

/-- With the coordinator key the kit holds a certificate bound to it, which authorizes
    `/sign` and the reads. Without it the certificate is bound to nothing, and a read needs
    the guardian's bearer credential. -/
def Net.open (vault : Sealed) (key : Option Node.Secret.Key)
    (bearers : Nat → Option ByteArray := fun _ => none) : Run Net := do
  let guard ← Node.Poison.create false false (pure true)
  -- `OPR-52`: a loopback guardian needs no credential, and any local process can be behind its port.
  unless vault.routable do return { vault, linker := guard.linker }
  let members ← vault.nodes.foldlM (fun keys node => do
    return keys ++ (← hexBytes node.channelPubkey 33 "channel key")) ByteArray.empty
  let coordinator ← hexBytes vault.manifest.coordinatorAuthPubkey 33 "coordinator key"
  let tls ← match key with
    | some key => Node.Http.Tls.create key vault.vault.manifestHash coordinator members (coordinatorBound := true)
    | none => Node.Http.Tls.unbound .empty vault.vault.manifestHash coordinator members
  let tls ← need tls "the TLS identity could not be created"
  return { vault, linker := guard.linker (some tls), bearers }

/-- The pinned endpoints of member `index`, in the manifest's order. -/
def Net.endpoints (net : Net) (index : Nat) : List String :=
  ((item? net.vault.nodes index).map (·.endpoints.toList)).getD []

/-- One request to one endpoint of member `index`, and whether it may have been received (`OPR-49`): it
    has not when the connect failed. No answer is an endpoint that could not be reached, did not prove
    the member's sealed key or gave no valid HTTP reply. -/
def Net.offer (net : Net) (index : Nat) (endpoint method path : String) (body : ByteArray := .empty)
    (millis := 10000) (limit := 1048576) : BaseIO (Bool × Option (Nat × ByteArray)) := do
  let proof : Node.Http.Proof := if net.vault.routable then .member index else .plain
  let some link ← Node.Http.connectLink net.linker endpoint millis proof | return (false, none)
  let length := if method == "GET" then "" else
    s!"Content-Type: application/json\r\nContent-Length: {body.size}\r\n"
  let authorization := match net.bearers index with
    | some credential => ["Authorization: Bearer ".toUTF8, credential, "\r\n".toUTF8]
    | none => []
  let head := Node.Secret.joined ([s!"{method} {path} HTTP/1.1\r\nHost: {endpoint}\r\n".toUTF8] ++ authorization ++
    [s!"{length}Connection: close\r\n\r\n".toUTF8])
  -- `OPR-50`: a reply to a request that can move money is complete only when the guardian ends the stream.
  let reply ← (Node.Http.roundTrip link head body limit (toEnd := path == "/sign")).run.toBaseIO
  link.close
  Node.Secret.wipe head
  if let .ok (.ok answer) := reply then return (true, some answer)
  return (true, none)

/-- A status other than 200 as the program repeats it (`OPR-8`). A hostile guardian can write a short PIN
    into the number, so one that no guardian answers with is not repeated. -/
def httpFailure (status : Nat) : String :=
  if [400, 401, 404, 405, 408, 413, 429, 500].contains status then s!"HTTP {status}" else "an unexpected HTTP status"

/-- One read over one endpoint. A guardian answers one read of its pending list at a time and turns away another
    with 429 (`API-22`), so it is asked again one second after the last time, for as long as one read may take. -/
private def Net.get (net : Net) (index : Nat) (endpoint path : String) : BaseIO (Option (Nat × ByteArray)) := do
  let last := (← IO.monoMsNow) + 10000
  repeat
    let started ← IO.monoMsNow
    let answer := (← net.offer index endpoint "GET" path (millis := last - started)).2
    let now ← IO.monoMsNow
    let next := max (started + 1000) now
    unless answer.any (·.1 == 429) && next < last do return answer
    IO.sleep (next - now).toUInt32
  return none

/-- A read surface of one member as JSON, over its first endpoint that answers, or why it has none. -/
def Net.read (net : Net) (index : Nat) (path : String) : BaseIO (Except String StrictJson.Value) := do
  let mut answer := none
  for endpoint in net.endpoints index do
    answer ← net.get index endpoint path
    if answer.isSome then break
  let some (status, body) := answer | return .error "unreachable"
  unless status == 200 do return .error (httpFailure status)
  let some text := String.fromUTF8? body | return .error "unreadable reply"
  -- The numbers of `API-17` to `API-19` have 64 bits. `skew_secs` repeats a time that a peer chose, which must
  -- not make the whole answer unreadable.
  match StrictJson.parseCold text with
  | .ok value => return .ok value
  | .error _ => return .error "unreadable reply"

end Operator
