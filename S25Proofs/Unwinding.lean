prelude
import S25Proofs.Accounting

namespace S25

def AdaptiveObserver := List (NodeId × PublicObs) → FederationAction

def runAdaptive (cfg : FederationConfig) (observer : AdaptiveObserver) :
    Nat → Federation → Federation
  | 0, world => world
  | fuel + 1, world => runAdaptive cfg observer fuel (world.step cfg (observer world.observations))

theorem nodeKeepsCutoff (cfg : FederationConfig) (world : Federation)
    (node : NodeId) (env : StepEnv) (action : Action) (crossed : world.crossedCutoff = true) :
    (world.applyNode cfg node env action).crossedCutoff = true := by
  cases config : cfg.nodes.find? (fun c => c.member.node == node) <;>
    cases state : world.lookup node <;> simp [Federation.applyNode, config, state, crossed]

theorem stepKeepsCutoff (cfg : FederationConfig) (world : Federation)
    (action : FederationAction) (crossed : world.crossedCutoff = true) :
    (world.step cfg action).crossedCutoff = true := by
  cases action with
  | attempt node env action => exact nodeKeepsCutoff cfg world node env action crossed
  | deliver index header token env =>
    simp only [Federation.step]
    split
    · exact crossed
    · exact nodeKeepsCutoff cfg _ _ _ _ crossed
  | extract key =>
    simp only [Federation.step]
    split <;> exact crossed

theorem adaptiveKeepsCutoff (cfg : FederationConfig) (observer : AdaptiveObserver)
    (fuel : Nat) (world : Federation) (crossed : world.crossedCutoff = true) :
    (runAdaptive cfg observer fuel world).crossedCutoff = true := by
  induction fuel generalizing world with
  | zero => exact crossed
  | succ _ ih => exact ih _ (stepKeepsCutoff cfg world _ crossed)

def BeforeCutoffUnwinding (a b : FederationConfig) (Related : Federation → Federation → Prop) : Prop :=
  ∀ l r action, Related l r → (l.step a action).crossedCutoff = false →
    (r.step b action).crossedCutoff = false → Related (l.step a action) (r.step b action)

theorem adaptiveObservationsFromUnwinding (a b : FederationConfig) (observer : AdaptiveObserver)
    (rel : Federation → Federation → Prop) (unwind : BeforeCutoffUnwinding a b rel)
    (observe : ∀ l r, rel l r → l.observations = r.observations)
    (fuel : Nat) (l r : Federation) (related : rel l r)
    (leftBelow : (runAdaptive a observer fuel l).crossedCutoff = false)
    (rightBelow : (runAdaptive b observer fuel r).crossedCutoff = false) :
    (runAdaptive a observer fuel l).observations = (runAdaptive b observer fuel r).observations := by
  induction fuel generalizing l r with
  | zero => exact observe l r related
  | succ n ih =>
    have observationEq := observe l r related
    simp only [runAdaptive] at leftBelow rightBelow ⊢
    rw [← observationEq] at rightBelow ⊢
    let action := observer l.observations
    have stepLeft : (l.step a action).crossedCutoff = false := by
      cases cutoff : (l.step a action).crossedCutoff
      · rfl
      · exact False.elim (Bool.false_ne_true (leftBelow.symm.trans (adaptiveKeepsCutoff a observer n _ cutoff)))
    have stepRight : (r.step b action).crossedCutoff = false := by
      cases cutoff : (r.step b action).crossedCutoff
      · rfl
      · exact False.elim (Bool.false_ne_true (rightBelow.symm.trans (adaptiveKeepsCutoff b observer n _ cutoff)))
    exact ih _ _ (unwind l r action related stepLeft stepRight) leftBelow rightBelow

theorem nodeLatchesMonotone (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) :
    (s.lockedDown = true → (Node.step cfg s env action).state.lockedDown = true) ∧
      (s.poisoned = true → (Node.step cfg s env action).state.poisoned = true) ∧
      (s.armed = true → (Node.step cfg s env action).state.armed = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro entered
    delta Node.step Node.stepWith Node.commitLatches
    cases action <;> simp [entered]
  · intro entered
    delta Node.step Node.stepWith Node.commitLatches
    cases action <;> simp [entered]
  · intro entered
    delta Node.step Node.stepWith Node.commitLatches
    simp [entered]

theorem escapeEligibilityIgnoresOrdinaryLatch (cfg : Config) (s : NodeState) (env : StepEnv)
    (c : Candidate) (escape : c.role = .escape) (lockdown : Bool) :
    c.eligible cfg { s with lockedDown := lockdown } env = c.eligible cfg s env := by
  simp [Candidate.eligible, escape, NodeState.selectedSlot]

end S25
