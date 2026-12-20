import Node.BackendJson

namespace Node.Rpc

open Http BackendJson

structure Client where
  post : String → ByteArray → Nat → Nat → WriteFence → Call ByteArray
  now : IO Nat

def localCore (endpoint auth : String) : Client :=
  ⟨fun path => Http.post endpoint path auth, IO.monoMsNow⟩

/-- Every write of this client goes through a link of the given poison guard. -/
def linkedCore (endpoint auth : String) (link : Linker) : Client :=
  ⟨fun path payload limit millis fence => Http.post endpoint path auth payload limit millis fence (some link),
    IO.monoMsNow⟩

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

private def exchange (client : Client) (path : String) (body : ByteArray) (count limit deadline : Nat)
    (fence := WriteFence.allow) : Call (List (Read J)) := do
  let now ← client.now
  if now ≥ deadline then throw .timeout
  let bytes ← client.post path body limit (deadline - now) fence
  if bytes.size > limit then throw .oversized
  if (← client.now) ≥ deadline then throw .timeout
  let rows ← liftExcept (parse bytes >>= array)
  unless rows.length == count do throw .malformed
  let mut results := Array.replicate rows.length (none : Option (Read J))
  for row in rows do
    let (id, value) ← liftExcept (decode row)
    let old := results
    if h : id < old.size then
      if old[id].isSome then throw .malformed
      results := old.set id (some value)
    else throw .malformed
  if (← client.now) ≥ deadline then throw .timeout
  return results.toList.filterMap id

/-- A batch is a single HTTP exchange. Correlate by id even if replies arrive out of order. -/
def batch (client : Client) (requests : List Request) (wallet := "") (build := false)
    (limit := 32 * 1024 * 1024) : Call (List (Read J)) := do
  let start ← client.now
  let deadline := start + (if build then 600000 else 60000)
  let body := "[" ++ String.intercalate "," (requests.zipIdx.map fun (r,i) => encode r i) ++ "]"
  let path := if wallet == "" then "/" else "/wallet/" ++ wallet
  exchange client path body.toUTF8 requests.length limit deadline

def call (client : Client) (method : String) (params := "") (wallet := "") (build := false)
    (limit := 32 * 1024 * 1024) : Call J := do
  let [answer] ← batch client [⟨method, params⟩] wallet build limit | throw .malformed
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
  let deadline := (← client.now) + 60000
  let result ← liftM <| Secret.withBytes (transactionBody tx preflight) fun body =>
    (exchange client "/" body 1 (32 * 1024 * 1024) deadline fence).run
  let [answer] ← liftExcept result | throw .malformed
  liftExcept answer

def optional (code : Int) (action : Call α) : Call (Option α) := do
  try return some (← action)
  catch e => if e == .rpc code then return none else throw e

end Node.Rpc
