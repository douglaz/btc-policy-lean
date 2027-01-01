namespace Node

namespace Budget

structure Config where
  maxAttempts : Nat := 5
  window : Nat := 3600
  backoff : List Nat := [0]
  lockout : Nat := 900
  deriving BEq

structure Verdict where
  private mk ::
  code : UInt8
  deriving BEq, DecidableEq

def Verdict.wrong : Verdict := ⟨0⟩
def Verdict.normal : Verdict := ⟨1⟩
def Verdict.duress : Verdict := ⟨2⟩

/-- These are the two evaluations already performed outside the sign lock. -/
structure Evaluations where
  normalMatches : Bool
  duressMatches : Bool

def select (checks : Evaluations) (bytes : Nat) : Verdict :=
  let duress := checks.duressMatches.toUInt8
  let normal := checks.normalMatches.toUInt8 &&& (duress ^^^ 1)
  let invalidLength := (bytes == 0).toUInt8 ||| (decide (64 < bytes)).toUInt8
  ⟨(normal ||| (duress <<< 1)) * (invalidLength ^^^ 1)⟩

structure State where
  failures : List Nat := []
  lockedUntil : Option Nat := none
  deriving DecidableEq

inductive Decision where
  | pass | wrong | locked
  deriving DecidableEq

structure Charge where
  next : State
  decision : Decision
  /-- The driver applies this duration after returning the locks. -/
  delay : Nat
  deriving DecidableEq

/-- `MAN-23`. The sample is elapsed monotonic seconds. Every result writes the same
    two budget fields. The first failing attempt that starts a lockout is still a wrong PIN. -/
def charge (cfg : Config) (state : State) (now : Nat) (verdict : Verdict) : Charge :=
  let lockedUntil := state.lockedUntil.filter (now < ·)
  let failures := state.failures.filter (fun seen => now ≤ seen + cfg.window)
  let wrong := verdict == .wrong
  let record := wrong && lockedUntil.isNone
  let count := failures.length
  let delay := if record then
    ((cfg.backoff.drop (min count (cfg.backoff.length - 1))).head?).getD 0 else 0
  let failures := if record then now :: failures else failures
  let lockedUntil := if record && cfg.maxAttempts ≤ count + 1 then
    some (now + delay + cfg.lockout) else lockedUntil
  let decision := if !record && lockedUntil.isSome then .locked else if wrong then .wrong else .pass
  ⟨⟨failures, lockedUntil⟩, decision, delay⟩

theorem charge_correct_pins (cfg : Config) (state : State) (now : Nat) :
    charge cfg state now .normal = charge cfg state now .duress := rfl

end Budget
end Node
