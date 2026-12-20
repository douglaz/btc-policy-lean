import Std.Time.DateTime.Timestamp

namespace Node.Clock

/-- The channel owns the monotonic origin. The deadline ticker uses the same
    suspend-lagging source, without rounding its absolute targets to seconds. -/
structure Source where
  unix : IO Nat
  nanos : IO Nat
  origin : Nat

def system : IO Source := do
  let unix := do
    let stamp ← Std.Time.Timestamp.now
    pure stamp.toSecondsSinceUnixEpoch.val.toNat
  return ⟨unix, IO.monoNanosNow, ← IO.monoNanosNow⟩

def second : Nat := 1000000000

end Node.Clock
