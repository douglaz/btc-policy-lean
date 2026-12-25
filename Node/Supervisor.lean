import Node.Backend

/-! `WTC-4`: the one supervisor of every long backend operation, for the node's scan, wallet load,
    import and history ranges, and for the operator's scan.

    `attempt` runs an operation once on a connection of its own in a background job. It has no
    total deadline. Quick progress calls run beside it, and nothing they say ends the operation or
    stands in for its result. The one exception is a whole stall window of samples that show nothing
    running: then the reply is not coming, and the connection is given up. `Pace` keeps the retry
    delay and the stall window between attempts. Nothing here takes a node lock. -/

namespace Node.Supervisor

open Http BackendJson Rpc

/-- What one successful progress read shows. The position counts in millionths of the work. -/
inductive Sample where
  | idle
  | running (position : Option Nat)
  deriving BEq

/-- What the supervisor tells its caller while the work goes on. -/
inductive Phase where
  | running (percent : Option Nat)
  /-- Another operation holds the backend. The percentage is the other operation's. -/
  | busy (percent : Option Nat)
  | stalled (percent : Option Nat)
  /-- The attempt failed, or its reply never came, and another follows. -/
  | retrying
  deriving BEq, Repr

/-- What the progress reads of one attempt have shown. -/
structure Watch where
  best : Option Nat := none
  /-- When the unbroken run of samples without advance began. -/
  quiet : Option Nat := none
  /-- When the unbroken run of samples that show nothing running began. -/
  idle : Option Nat := none
  stalled : Bool := false

/-- Only a higher position is an advance. A failed read breaks either run and says nothing else. -/
def Watch.step (watch : Watch) (now window : Nat) : Option Sample → Watch
  | none | some (.running none) => { watch with quiet := none, idle := none }
  | some .idle => { watch with quiet := none, idle := some (watch.idle.getD now) }
  | some (.running (some position)) =>
    if watch.best.all (· < position) then { best := some position, quiet := some now }
    else
      let since := watch.quiet.getD now
      { watch with quiet := some since, idle := none, stalled := watch.stalled || since + window ≤ now }

/-- The operation is not running and no complete reply came for one whole window. -/
def Watch.lost (watch : Watch) (now window : Nat) : Bool := watch.idle.any (· + window ≤ now)

/-- What the retries of one piece of work remember. -/
structure Pace where
  /-- The operation whose stalls the window counts. -/
  op : Option Long := none
  /-- Stall retries of that operation. Each one doubles its window. -/
  stalls : Nat := 0
  /-- Consecutive failures. Each one doubles the delay, up to its bound. -/
  failures : Nat := 0

def Pace.window (pace : Pace) (limits : Limits) : Nat := limits.stall * 2 ^ pace.stalls

/-- Waits out the retry delay and counts the failure. -/
def pause (client : Client) (pace : IO.Ref Pace) : IO Unit := do
  let failures := (← pace.get).failures
  pace.modify ({ · with failures := failures + 1 })
  -- The exponent needs no more than the bound over the first delay.
  client.wait [] (min client.limits.retryMax (client.limits.retry * 2 ^ min failures 16))

/-- A decimal fraction of one in millionths. -/
private def millionths (value : J) : Option Nat := do
  let .number text := value | none
  if text.any (fun c => c == 'e' || c == 'E') then return 0
  match text.splitOn "." with
  | [whole] => return (← whole.toNat?) * 1000000
  | [whole, rest] => return (← whole.toNat?) * 1000000 + (← ((rest ++ "000000").take 6).toString.toNat?)
  | _ => none

/-- One quick progress read of the operation. A wallet that is still opening has none. -/
def sample (client : Client) (op : Long) : Call Sample := do
  let wallet : String → Call Sample := fun name => do
    match ← liftExcept (field (← call client "getwalletinfo" "" name) "scanning") with
    | .bool false => return .idle
    | scanning => return .running ((field? scanning "progress").bind millionths)
  match op with
  | .scan _ =>
    match ← call client "scantxoutset" "\"status\"" with
    | .null => return .idle
    | status => return .running (some ((← liftExcept (field status "progress" >>= nat)) * 10000))
  | .load name | .register name _ _ | .rescan name _ _ => wallet name

private def percent (position : Option Nat) : Option Nat := position.map (min 100 <| · / 10000)

/-- The backend is doing other work, or its reservation is held for a moment. -/
def busy : Long → Failure → Bool
  | .scan _, .rpc (-8) => true
  | .load _, .rpc (-4) | .register .., .rpc (-4) | .rescan .., .rpc (-4) => true
  | _, _ => false

/-- One attempt at one operation. Its failure leaves the caller to look at the backend's state
    before the next one: the operation may have completed. The caller starts a new `Pace` when the
    work is done. -/
def attempt (client : Client) (pace : IO.Ref Pace) (op : Long) (report : Phase → IO Unit := fun _ => pure ())
    (halted : IO Bool := pure false) (limit := replyLimit) : Call J := do
  pace.modify fun pace => if pace.op == some op then pace else { pace with op := some op, stalls := 0 }
  let window := (← pace.get).window client.limits
  let closed ← IO.Promise.new
  let job ← IO.asTask (prio := .dedicated) (op.send client closed limit).run
  let done := job.map (fun _ => ()) (sync := true)
  let mut watch : Watch := {}
  let mut lost := false
  try
    repeat
      client.wait [done] client.limits.poll
      if ← IO.hasFinished job then break
      if ← halted then throw .cancelled
      let read ← IO.asTask (prio := .dedicated) (sample client op).run
      let _ ← IO.waitAny [done, read.map (fun _ => ()) (sync := true)]
      if ← IO.hasFinished job then break
      let seen := match ← IO.wait read with
        | .ok (.ok seen) => some seen
        | _ => none
      let now ← client.now
      watch := watch.step now window seen
      if watch.lost now window then
        lost := true
        break
      let shown := match seen with
        | some (.running position) => percent position
        | _ => none
      report (if watch.stalled then .stalled shown else .running shown)
  finally closed.resolve ()
  let outcome : Except Failure J ← if lost then pure (.error .transport) else
    match ← IO.wait job with
    | .ok outcome => pure outcome
    | .error _ => pure (.error .transport)
  match outcome with
  | .ok reply => return reply
  | .error failure =>
    if lost || watch.stalled then pace.modify fun pace => { pace with stalls := pace.stalls + 1 }
    throw failure

/-- One confirmed vault output. -/
structure Coin where
  point : Backend.Point
  amount : Nat
  height : Nat
  deriving BEq, Repr

/-- Every confirmed unspent output of one script at one block. -/
structure Inventory where
  anchor : Backend.Anchor
  coins : List Coin

/-- A scan reply. `none` is a scan that something ended early. -/
private def inventory (script : ByteArray) (reply : J) : Read (Option Inventory) := do
  unless ← field reply "success" >>= bool do return none
  let anchor : Backend.Anchor := ⟨← field reply "height" >>= nat, ← field reply "bestblock" >>= hash⟩
  let coins ← (← field reply "unspents" >>= array).mapM fun row => do
    unless (← field row "scriptPubKey" >>= hex) == script do throw .malformed
    return (⟨(← field row "txid" >>= hash, ← field row "vout" >>= nat), ← field row "amount" >>= amount,
      ← field row "height" >>= nat⟩ : Coin)
  unless (Std.HashSet.ofList (coins.map (·.point))).size == coins.length do throw .malformed
  return some ⟨anchor, coins⟩

/-- The failures that say nothing about the call: its deadline passed, its connection was lost, or
    the backend can serve no call at the moment. In Core that is error -28 while it starts and
    HTTP 503 while its queue is full. -/
def unanswered : Failure → Bool
  | .timeout | .transport | .unavailable | .rpc (-28) => true
  | _ => false

/-- The full scan, started again until one complete reply. Nothing but that reply is a result.
    `terminal` names the failures the caller does not want repeated. -/
def scan (client : Client) (script : ByteArray) (report : Phase → IO Unit) (halted : IO Bool := pure false)
    (terminal : Failure → Bool := fun _ => false) (limit := replyLimit) : Call Inventory := do
  let pace ← IO.mkRef {}
  let op := Long.scan script
  repeat
    if ← halted then throw .cancelled
    let outcome : Except Failure (Option Inventory) ← (do
      liftExcept (inventory script (← attempt client pace op report halted limit)) : Call _).run
    match outcome with
    | .ok (some found) => return found
    | .ok none => report .retrying
    | .error failure =>
      if failure == .cancelled || terminal failure then throw failure
      if busy op failure then
        let other : Except Failure Sample ← (sample client op).run
        report (.busy (match other with | .ok (Sample.running position) => percent position | _ => none))
      else report .retrying
    pause client pace
  throw .cancelled

end Node.Supervisor
