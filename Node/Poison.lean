import S25Core.Lifecycle
import Node.Http
import Node.Share

namespace Node.Poison

abbrev Rank := S25.LockRank

private opaque CellType : NonemptyType

/-- The guard's native word. An opaque type is counted as an object, as C returns one. -/
private def Cell : Type := CellType.type

private instance : Nonempty Cell := CellType.property

@[extern "btc_policy_node_guard_create"]
private opaque newCell (locked poisoned : Bool) : BaseIO Cell

@[extern "btc_policy_node_guard_read"]
private opaque readCell (state : @& Cell) (history : Bool) : BaseIO UInt64 := pure 3

@[extern "btc_policy_node_guard_close"]
private opaque closeCell (state : @& Cell) (poisoned : Bool) : BaseIO Bool := pure false

@[extern "btc_policy_node_guard_heartbeat"]
private opaque tickCell (state : @& Cell) (rawWall : UInt64) : BaseIO Bool := pure false

@[extern "btc_policy_node_guard_compare"]
private opaque compareCell (state : @& Cell) (history : Bool) (expected next : UInt64) : BaseIO Bool := pure false

@[extern "btc_policy_node_guard_wallet"]
private opaque walletCell (state : @& Cell) (serving : Bool) : BaseIO Bool := pure false

@[extern "btc_policy_node_guard_sever"]
private opaque severCell (state : @& Cell) : BaseIO Bool := pure false

@[extern "btc_policy_node_link_open"]
private opaque openLink (state : @& Cell) (port : UInt16) (millis : UInt64) : BaseIO (Option Http.Link) :=
  pure none

@[extern "btc_policy_node_link_address"]
private opaque openAddress (state : @& Cell) (host : @& String) (port : UInt16)
    (millis : UInt64) : BaseIO (Option Http.Link) := pure none

@[extern "btc_policy_node_link_dial"]
private opaque dialLink (state : @& Cell) (tls : @& Http.Tls) (host : @& String) (port : UInt16)
    (expect : UInt32) (pin : @& ByteArray) (millis : UInt64) (found : @& IO.Ref (Array String)) :
    BaseIO (Option Http.Link) := pure none

structure State where
  private mk ::
  private cell : Cell
  private persist : BaseIO Bool

structure Snapshot where
  locked : Bool
  poisoned : Bool
  heartbeat : Option Nat
  walletServing : Bool := false
  deriving DecidableEq, BEq, Repr, Nonempty

def create (locked poisoned : Bool) (persist : BaseIO Bool) : BaseIO State := do
  return ⟨← newCell locked poisoned, persist⟩

private def Snapshot.decode (bits : UInt64) : Snapshot :=
  let tick := (bits >>> 3).toNat
  ⟨bits &&& 1 != 0, bits &&& 2 != 0, if tick == 0 then none else some ((tick - 1) * 10),
    bits &&& 4 != 0⟩

private def Snapshot.encode (view : Snapshot) : UInt64 :=
  let tick := (view.heartbeat.map (fun wall => wall / 10 + 1)).getD 0
  (tick.toUInt64 <<< 3) ||| view.locked.toNat.toUInt64 ||| (view.poisoned.toNat.toUInt64 <<< 1) |||
    (view.walletServing.toNat.toUInt64 <<< 2)

def State.snapshot (state : State) : BaseIO Snapshot :=
  Snapshot.decode <$> readCell state.cell false

def State.historyUsed (state : State) : BaseIO UInt64 := readCell state.cell true

/-- Store writers serialize publication of the history level independently of the latch word. -/
def State.publishHistory (state : State) (level : UInt64) : BaseIO Unit := do
  let prior ← state.historyUsed
  if prior != level then
    let _ ← compareCell state.cell true prior level

def State.locked (state : State) : BaseIO Bool := return (← state.snapshot).locked

def State.poisoned (state : State) : BaseIO Bool := return (← state.snapshot).poisoned

def State.tick (state : State) (rawWall : Nat) : BaseIO Unit := do
  if rawWall < UInt64.size then
    let _ ← tickCell state.cell rawWall.toUInt64

/-- The compare-and-set publishes the volatile latch before any attempt to persist it.
    Only the first caller attempts persistence. Poison freezes the same heartbeat word. -/
private def State.close (state : State) (poisoned : Bool) : BaseIO Unit := do
  if ← closeCell state.cell poisoned then
    let _ ← state.persist

def State.force (state : State) : BaseIO Unit := state.close false

def Snapshot.applyTo (view : Snapshot) (state : S25.NodeState) : S25.NodeState :=
  { state with lockedDown := view.locked, poisoned := view.poisoned, lastDeadlineTick := view.heartbeat }

def Snapshot.deadline (view : Snapshot) (due : Bool) (raw : UInt64) : Snapshot :=
  let env : S25.StepEnv := { rawWall := raw.toNat, nowEff := 0, nowMono := 0, chanHighWater := 0 }
  let state := view.applyTo {}
  { view with locked := view.locked || due
              heartbeat := (state.deadlineTick env).lastDeadlineTick }

def Snapshot.close (view : Snapshot) : Snapshot :=
  { view with locked := true, poisoned := true }

structure Publication where
  private mk ::
  before : Snapshot
  after : Snapshot
  deriving Nonempty

def Publication.persistRequired (publication : Publication) : Bool :=
  !publication.before.locked && publication.after.locked

/-- Publish a guard transition at one linearization point. A concurrent update
    retries the transition against the current word. -/
private partial def State.publish (state : State) (next : Snapshot → Snapshot) : BaseIO Publication := do
  let bits ← readCell state.cell false
  let before := Snapshot.decode bits
  let after := next before
  if ← compareCell state.cell false bits after.encode then
    return ⟨before, after⟩
  state.publish next

def State.publishDeadline (state : State) (due : Bool) (raw : UInt64) : BaseIO Publication :=
  state.publish (fun view => view.deadline due raw)

def State.persistPublication (guard : State) (publication : Publication) : BaseIO Unit := do
  if publication.persistRequired then
    let _ ← guard.persist

/-- Outbound links whose writes this guard orders against its poison bit. Without a TLS
    identity only plaintext loopback links open. A dial that resolves a name of `book` leaves the
    addresses there before it connects. -/
def State.linker (state : State) (tls : Option Http.Tls := none) (book : Share.Book := {}) : Http.Linker :=
  fun dial millis => do
  match dial.proof, tls with
  | .plain, _ => openLink state.cell dial.port millis
  | .backend, _ => openAddress state.cell dial.host dial.port millis
  | .member index, some tls =>
    dialLink state.cell tls dial.host dial.port (4 + index.toUInt32) .empty millis (← book.cell dial.host)
  | .key pin, some tls => dialLink state.cell tls dial.host dial.port 3 pin millis (← book.cell dial.host)
  | _, none => pure none

/-- Aborts every link that has started a write once poison is published. Takes no lock. -/
def State.sever (state : State) : BaseIO Unit := do
  let _ ← severCell state.cell

/-- Publishes poison, then severs the links, then persists. -/
def State.latchPoison (state : State) : BaseIO Unit := do
  let publication ← state.publish Snapshot.close
  state.sever
  state.persistPublication publication

def State.fail (state : State) (_rank : Rank) (_parent : Option Rank) : BaseIO Unit := state.latchPoison

def State.walletServing (state : State) (serving : Bool) : BaseIO Unit := do
  let _ ← walletCell state.cell serving

end Node.Poison
