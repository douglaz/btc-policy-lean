import Node.Clock
import Std.Internal.UV.Timer

namespace Node.Drivers

inductive Kind
  | deadline | release | watch
  deriving BEq

def interval : Kind → Nat
  | .deadline | .release => Clock.second
  | .watch => 10 * Clock.second

/-- Absolute targets even after a slow deadline tick. The backend passes take
    their next interval from completion. -/
def loop (kind : Kind) (clock : Clock.Source) (waitUntil : Nat → IO Bool)
    (pass : IO Unit) : IO Nat := do
  let immediate := kind == .deadline || kind == .watch
  let mut due := (← clock.nanos) + if immediate then 0 else interval kind
  let mut count := 0
  while ← waitUntil due do
    pass
    count := count + 1
    let base ← if kind == .deadline then pure due else clock.nanos
    due := base + interval kind
  return count

abbrev Job := Task (Except IO.Error Nat)

def join (job : Task (Except IO.Error α)) : IO α := do
  match ← IO.wait job with
  | .ok result => return result
  | .error e => throw e

/-- The deadline thread sleeps against its own monotonic targets. It waits neither on the event
    loop nor on the runtime's task lock, which a thread that cannot start holds for up to a minute:
    `stopped` reads plain cells, never a promise or a task. -/
def waitDeadline (clock : Clock.Source) (stopped : IO Bool) (target : Nat) : IO Bool := do
  repeat
    if ← stopped then return false
    let now ← clock.nanos
    if now ≥ target then return true
    IO.sleep (min 1000 ((target - now + 999999) / 1000000)).toUInt32
  return false

/-- Backend schedulers wait on a timer or the stop. -/
def waitFor (clock : Clock.Source) (stop : IO.Promise Unit) (halted : IO Bool) (target : Nat) :
    IO Bool := do
  repeat
    if (← stop.isResolved) || (← halted) then return false
    let now ← clock.nanos
    if now ≥ target then return true
    let millis := (target - now + 999999) / 1000000
    let timer ← Std.Internal.UV.Timer.mk millis.toUInt64 false
    try
      let alarm ← timer.next
      let _ ← IO.waitAny [alarm.result?, stop.result?]
    finally
      timer.stop
  return false

end Node.Drivers
