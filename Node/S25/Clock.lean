import Node.Clock
import S25Core.State

namespace Node.S25Clock

structure RawWall where
  seconds : UInt64

structure EffectiveWall where
  seconds : Nat

structure HotClock where
  originNanos : Nat

structure Monotonic where
  seconds : Nat

def nowEff (rawWall : RawWall) (coordHighWater : Nat) : EffectiveWall :=
  ⟨max coordHighWater rawWall.seconds.toNat⟩

def nowMono (clock : HotClock) (nanos : Nat) : Monotonic :=
  ⟨(nanos - clock.originNanos) / Clock.second⟩

def rawWall (source : Clock.Source) : IO RawWall := do
  let seconds ← source.unix
  if seconds < UInt64.size then return ⟨seconds.toUInt64⟩
  throw (IO.userError "wall clock out of range")

def environment (state : S25.NodeState) (raw : RawWall) (mono : Monotonic)
    (input : S25.StepEnv) : S25.StepEnv :=
  { input with rawWall := raw.seconds.toNat, nowEff := (nowEff raw state.coordHighWater).seconds
               nowMono := mono.seconds, chanHighWater := state.chanHighWater }

def sample (source : Clock.Source) (state : S25.NodeState) (input : S25.StepEnv) : IO S25.StepEnv := do
  let raw ← rawWall source
  return environment state raw (nowMono ⟨source.origin⟩ (← source.nanos)) input

def noInput : S25.StepEnv :=
  { rawWall := 0, nowEff := 0, nowMono := 0, chanHighWater := 0, relayWorkerOwnsRows := true }

end Node.S25Clock
