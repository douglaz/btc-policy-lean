import Std.Sync.Mutex
import Node.Clock
import Node.Poison
import S25Core.Node

namespace Node.Locks

open Poison (Rank)

structure Counts where
  signs : Nat := 0
  stores : Nat := 0
  nested : Nat := 0
  contended : Nat := 0
  waitNs : Nat := 0

/-- Thread-affine marker minted inside a dedicated task. A nested call uses
    the same marker. Passing it to another worker fails before acquisition. -/
structure Section where
  private mk ::
  tid : UInt64
  private held : IO.Ref (Option Rank)
  private totals : IO.Ref Counts

def Section.counts (s : Section) : IO Counts := s.totals.get

def spawn (run : Section → IO α) : BaseIO (Task (Except IO.Error α)) :=
  IO.asTask (prio := .dedicated) do
    run ⟨← IO.getTID, ← IO.mkRef Option.none, ← IO.mkRef {}⟩

/-- The same ranked mutex pair backs both runtime state holders. -/
structure Gates where
  private mk ::
  private sign : Std.BaseMutex
  private store : Std.BaseMutex
  guard : Poison.State

def Gates.create (guard : Poison.State) : BaseIO Gates := do
  return ⟨← Std.BaseMutex.new, ← Std.BaseMutex.new, guard⟩

/-- Every nested acquisition goes from sign to store, so no two sections can
    each hold the lock the other waits for. -/
theorem lock_order_acyclic (held next : Rank) :
    S25.LockRank.canEnter (some held) next = true → held = .sign ∧ next = .store := by
  cases held <;> cases next <;> decide

def Gates.critical (s : Gates) (m : Section) (rank : Rank) (clock : Clock.Source)
    (body : IO α) (retiring := false) : IO α := do
  unless m.tid == (← IO.getTID) do throw (IO.userError "blocking thread required")
  let parent ← m.held.get
  unless S25.LockRank.canEnter parent rank do
    throw (IO.userError "lock order")
  let mutex := if rank == .sign then s.sign else s.store
  let mut elapsed := Option.none
  unless ← mutex.tryLock do
    let start ← clock.nanos
    mutex.lock
    elapsed := some start
  try
    m.held.set (some rank)
    let waitNs ← match elapsed with
      | Option.none => pure 0
      | some start => do pure ((← clock.nanos) - start)
    m.totals.modify fun c =>
      { signs := c.signs + (rank == .sign).toNat, stores := c.stores + (rank == .store).toNat
        nested := c.nested + parent.isSome.toNat
        contended := c.contended + elapsed.isSome.toNat, waitNs := c.waitNs + waitNs }
    if !retiring && (← s.guard.poisoned) then throw (IO.userError "critical lock poisoned")
    body
  catch e =>
    s.guard.fail rank parent
    throw e
  finally
    m.held.set parent
    mutex.unlock

/-- Read the poison publication at the transport handoff, after the caller
    validates its binding while holding the store locks. -/
def gatedWrite [Monad m] (read : m Poison.Snapshot) (valid : Bool) (start : m (Option α)) :
    m (Option α) := do
  if !valid || (← read).poisoned then return Option.none
  start

end Node.Locks
