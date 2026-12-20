prelude
import S25Core
import Init.Omega

namespace S25

inductive Reachable (cfg : Config) : NodeState → Prop where
  | initial : Reachable cfg (Node.initial cfg)
  | step {state} : Reachable cfg state → ∀ env action, Reachable cfg (Node.step cfg state env action).state

theorem addAuthorityKeeps (log : List Authority) (key old : Authority) (h : old ∈ log) :
    old ∈ Federation.addAuthority log key := by
  unfold Federation.addAuthority
  split
  · exact h
  · exact List.mem_append_left _ h

theorem collectKeepsAuthority (w : Federation) (node : NodeId) (result : StepResult)
    (key : Authority) (h : key ∈ w.exposedAuthority) :
    key ∈ (w.collect node result).exposedAuthority := by
  change key ∈ List.foldl _ w.exposedAuthority result.effects
  generalize result.effects = effects
  generalize w.exposedAuthority = log at h ⊢
  induction effects generalizing log with
  | nil => exact h
  | cons e rest ih =>
    simp only [List.foldl_cons]
    cases e with
    | authority row => exact ih _ (addAuthorityKeeps _ row.authority key h)
    | relay | wirePartial | handoff => exact ih _ h

theorem armStopsHot (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate)
    (hot : c.role = .hot) (armed : s.armed = true) :
    c.eligible cfg s env = false := by
  simp [Candidate.eligible, hot, armed]

theorem eligibleHotMature (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate)
    (hot : c.role = .hot) (eligible : c.eligible cfg s env = true) :
    c.reservedAt ≤ env.nowMono ∧ cfg.policy.hold ≤ env.nowMono - c.reservedAt := by
  simp [Candidate.eligible, hot, Candidate.holdMature, Bool.and_eq_true] at eligible
  omega

theorem tickLocks (cfg : Config) (s : NodeState) (env : StepEnv) :
    (Node.step cfg s env .deadlineTick).state.lockedDown =
      (s.lockedDown || s.cutoff (env.effective s).nowEff) := by
  rfl

theorem poisonLocks (cfg : Config) (s : NodeState) (env : StepEnv) :
    (Node.step cfg s env .poisonLatch).state.poisoned = true ∧
      (Node.step cfg s env .poisonLatch).state.lockedDown = true := by
  exact ⟨rfl, rfl⟩

end S25
