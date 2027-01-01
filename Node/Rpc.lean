import Node.BackendJson
import Node.Poison
import Lean.Data.Json
import Std.Internal.UV.Timer

namespace Node.Rpc

open Http BackendJson

/-- `WTC-4`'s times in milliseconds. The programs always run with these values. Only the test
    binary builds others. -/
structure Limits where
  /-- The deadline of a quick call, from before connect through the complete reply. -/
  quick : Nat := 60000
  /-- Between two progress reads of one long operation. -/
  poll : Nat := 10000
  /-- The first stall window. -/
  stall : Nat := 600000
  /-- The first retry delay, and the bound its doubling stops at. -/
  retry : Nat := 1000
  retryMax : Nat := 60000
  /-- Between two passes of the vault cache refresher (`STO-13`). -/
  refresh : Nat := 10000

/-- Waits until one of the tasks ends or the milliseconds pass. -/
def waitReal (tasks : List (Task Unit)) (millis : Nat) : IO Unit := do
  let timer ← Std.Internal.UV.Timer.mk millis.toUInt64 false
  try
    let alarm ← timer.next
    let _ ← IO.waitAny (alarm.result?.map (fun _ => ()) (sync := true) :: tasks)
      (by simp)
  finally timer.stop

/-- A backend and the clock its calls are timed on. -/
structure Client where
  post : String → ByteArray → Nat → Nat → WriteFence → Call ByteArray
  now : IO Nat
  /-- One quick exchange whose reply is cut while it is read (`Http.Cut`). Only `Backend.block` uses it. -/
  postCut : String → ByteArray → Nat → Nat → Call ByteArray :=
    fun path payload limit millis => post path payload limit millis .allow
  /-- One exchange with no deadline. Only `Long.send` uses it. -/
  long : String → ByteArray → Nat → IO.Promise Unit → Call ByteArray := fun _ _ _ _ => throw .internal
  wait : List (Task Unit) → Nat → IO Unit := waitReal
  limits : Limits := {}

def localCore (endpoint auth : String) (limits : Limits := {}) : Client :=
  { post := fun path payload limit millis fence => Http.post endpoint path auth payload limit millis fence
    now := IO.monoMsNow
    postCut := fun path payload limit millis => Http.post endpoint path auth payload limit millis .allow (cut := true)
    long := fun path payload limit closed => Http.postLong endpoint path (pure auth.toUTF8) payload limit closed, limits }

/-- The operator's own backend. `credential` gives the base64 credential for one exchange, which wipes it
    (`OPR-17`). A reply is complete with the length that it declares, though the connection stays open
    (`OPR-50`). -/
def cookieCore (endpoint : String) (credential : Call ByteArray) : Client :=
  { post := fun path payload limit millis fence => Http.postWith endpoint path credential payload limit millis fence
    now := IO.monoMsNow
    postCut := fun path payload limit millis => Http.postWith endpoint path credential payload limit millis .allow (cut := true)
    long := fun path payload limit closed => Http.postLong endpoint path credential payload limit closed (beyond := true) }

/-- Every write of this client goes through a link of the given poison guard. -/
def linkedCore (endpoint auth : String) (link : Linker) : Client :=
  { post := fun path payload limit millis fence => Http.post endpoint path auth payload limit millis fence (some link)
    now := IO.monoMsNow }

/-- The guardian's host credential stays locked between calls. Each HTTP exchange consumes
    its own copy. An interrupt of a long call only severs that call's link. -/
def guardianCore (endpoint : String) (auth : Secret.Locked) (guard : Poison.State)
    (limits : Limits := {}) : Client :=
  let credential : Call ByteArray := liftM auth.forExchange
  let post := fun path payload limit millis fence =>
    Http.postBackend endpoint path credential payload limit millis fence guard.linker
  { post, now := IO.monoMsNow, limits,
    postCut := fun path payload limit millis =>
      Http.postBackend endpoint path credential payload limit millis .allow guard.linker (cut := true)
    long := fun path payload limit closed => do
      let linkGuard ← Poison.create false false (pure true)
      let _ ← BaseIO.mapTask (fun _ => linkGuard.latchPoison) closed.result? (sync := true)
      Http.postBackend endpoint path credential payload limit (UInt64.size - 1) .allow linkGuard.linker }

def Client.until (client : Client) (deadline : Nat) : Client :=
  { client with post := fun path body size millis fence => do
      let span := min millis (deadline - (← client.now))
      if span == 0 then throw .timeout
      client.post path body size span fence }

structure Request where
  method : String
  params : String := ""

/-- Only fixed method names and typed, locally rendered arguments reach this encoder. -/
private def requestHead (method : String) (id : Nat) : String :=
  "{\"jsonrpc\":\"2.0\",\"id\":" ++ toString id ++ ",\"method\":\"" ++ method ++ "\",\"params\":["

private def encode (r : Request) (id : Nat) : String :=
  requestHead r.method id ++ r.params ++ "]}"

private def decode (r : J) : Read (Nat × Read J) := do
  unless (← str (← field r "jsonrpc")) == "2.0" do throw .malformed
  let id ← nat (← field r "id")
  match field? r "result", field? r "error" with
  | some value, none => return (id, .ok value)
  | none, some err => return (id, .error (.rpc (← int (← field err "code"))))
  | _, _ => throw .malformed

/-- The answers of one batch in request order. -/
private def answers (bytes : ByteArray) (count : Nat) : Read (List (Read J)) := do
  let rows ← parse bytes >>= array
  unless rows.length == count do throw .malformed
  let mut results := Array.replicate rows.length (none : Option (Read J))
  for row in rows do
    let (id, value) ← decode row
    let old := results
    if h : id < old.size then
      if old[id].isSome then throw .malformed
      results := old.set id (some value)
    else throw .malformed
  return results.toList.filterMap id

private def exchange (client : Client) (path : String) (body : ByteArray) (count limit deadline : Nat)
    (fence := WriteFence.allow) (cut := false) : Call (List (Read J)) := do
  let now ← client.now
  if now ≥ deadline then throw .timeout
  let bytes ← if cut then client.postCut path body limit (deadline - now)
    else client.post path body limit (deadline - now) fence
  if bytes.size > limit then throw .oversized
  if (← client.now) ≥ deadline then throw .timeout
  let rows ← liftExcept (answers bytes count)
  if (← client.now) ≥ deadline then throw .timeout
  return rows

def replyLimit : Nat := 32 * 1024 * 1024

private def bodyOf (requests : List Request) : ByteArray :=
  ("[" ++ String.intercalate "," (requests.zipIdx.map fun (r,i) => encode r i) ++ "]").toUTF8

private def pathOf (wallet : String) : String := if wallet == "" then "/" else "/wallet/" ++ wallet

/-- A batch of quick calls is a single HTTP exchange under one deadline. Correlate by id even if
    replies arrive out of order. -/
def batch (client : Client) (requests : List Request) (wallet := "") (limit := replyLimit) (cut := false) :
    Call (List (Read J)) := do
  let deadline := (← client.now) + client.limits.quick
  exchange client (pathOf wallet) (bodyOf requests) requests.length limit deadline (cut := cut)

/-- One quick call. -/
def call (client : Client) (method : String) (params := "") (wallet := "") (limit := replyLimit)
    (cut := false) : Call J := do
  let [answer] ← batch client [⟨method, params⟩] wallet limit cut | throw .malformed
  liftExcept answer

/-- The closed set of long backend operations (`WTC-4`). Every other call is quick. -/
inductive Long where
  /-- The full UTXO-set scan for one script. -/
  | scan (script : ByteArray)
  | load (wallet : String)
  /-- Registers one descriptor from now on. A nonempty label goes on its address. -/
  | register (wallet descriptor label : String)
  /-- An inclusive height range of wallet history. -/
  | rescan (wallet : String) (first last : Nat)
  deriving BEq

private def quote (text : String) : String := (Lean.Json.str text).compress

private def Long.request : Long → String × Request
  | .scan script => ("", ⟨"scantxoutset", s!"\"start\",[\"raw({Verifier.hexEncode script})\"]"⟩)
  | .load wallet => ("", ⟨"loadwallet", s!"{quote wallet},false"⟩)
  | .register wallet descriptor label =>
    let named := if label == "" then "" else s!",\"label\":{quote label}"
    (wallet, ⟨"importdescriptors", s!"[\{\"desc\":{quote descriptor},\"timestamp\":\"now\"{named}}]"⟩)
  | .rescan wallet first last => (wallet, ⟨"rescanblockchain", s!"{first},{last}"⟩)

/-- Sends the operation on a connection of its own, which stays open until the complete reply, a
    transport failure or `closed`. -/
def Long.send (op : Long) (client : Client) (closed : IO.Promise Unit) (limit := replyLimit) : Call J := do
  let (wallet, request) := op.request
  let bytes ← client.long (pathOf wallet) (bodyOf [request]) limit closed
  if bytes.size > limit then throw .oversized
  let [answer] ← liftExcept (answers bytes 1) | throw .malformed
  liftExcept answer

private def transactionBody (tx : @& ByteArray) (preflight : Bool) : ByteArray :=
  let method := if preflight then "testmempoolaccept" else "sendrawtransaction"
  let start := ("[" ++ requestHead method 0 ++ (if preflight then "[\"" else "\"")).toUTF8
  let ending := (if preflight then "\"]]}]" else "\"]}]").toUTF8
  Secret.frameHex start tx ending

/-- Encode a signed transaction directly into the scoped request buffer.
    The fence decides, after the connection opens, whether its bytes are written. -/
def callTx (client : Client) (tx : @& ByteArray) (preflight : Bool) (fence : WriteFence) :
    Call J := do
  let deadline := (← client.now) + client.limits.quick
  let result ← liftM <| Secret.withBytes (transactionBody tx preflight) fun body =>
    (exchange client "/" body 1 (32 * 1024 * 1024) deadline fence).run
  let [answer] ← liftExcept result | throw .malformed
  liftExcept answer

def optional (code : Int) (action : Call α) : Call (Option α) := do
  try return some (← action)
  catch e => if e == .rpc code then return none else throw e

end Node.Rpc
