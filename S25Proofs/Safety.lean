prelude
import S25Proofs.Laws
import S25Proofs.Select

namespace S25

theorem capDeadlineLe (cfg : Config) (now deadline : Nat) (c : Candidate) :
    Candidate.capDeadline cfg now deadline c ≤ deadline := by
  simp only [capDeadlineEq]
  split <;> omega

theorem foldCapLe (cfg : Config) (now : Nat) (candidates : List Candidate) (start : Nat) :
    candidates.foldl (Candidate.capDeadline cfg now) start ≤ start := by
  induction candidates generalizing start with
  | nil => simp
  | cons c rest ih =>
    exact Nat.le_trans (ih _) (capDeadlineLe cfg now start c)

theorem foldCapDominates (cfg : Config) (now : Nat) (candidates : List Candidate)
    (start : Nat) (c : Candidate) (resident : c ∈ candidates) (domain : c.inHotDomain cfg now = true) :
    candidates.foldl (Candidate.capDeadline cfg now) start ≤ c.fireAt - cfg.policy.epsilon := by
  induction candidates generalizing start with
  | nil => simp at resident
  | cons first rest ih =>
    simp only [List.mem_cons] at resident
    simp only [List.foldl_cons]
    rcases resident with rfl | restMem
    · exact Nat.le_trans (foldCapLe cfg now rest _) (by simp [capDeadlineEq, domain, Nat.min_le_right])
    · exact ih _ restMem

theorem authorizeIneligible (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate)
    (id : Digest) (mode : PartialMode) (found : Candidate.find s id = some c)
    (blocked : c.eligible cfg s env = false) :
    (s.authorize cfg env id mode).effects = [] := by
  simp [NodeState.authorize, found, blocked, Transition.refuse]
  split <;> rfl

theorem authorizeMissingProvenance (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate)
    (id : Digest) (mode : PartialMode) (found : Candidate.find s id = some c)
    (unaccepted : c.checked ∉ s.retainedHistory.accepted) :
    (s.authorize cfg env id mode).effects = [] := by
  have missing : s.hasProvenance c = false := by
    simp only [NodeState.hasProvenance, List.any_eq_false]
    intro tx member eq
    exact unaccepted (of_decide_eq_true eq ▸ member)
  simp [NodeState.authorize, found, missing, Transition.refuse]
  split <;> first | rfl | (split <;> rfl)

theorem escapeHandoffCoverage (cfg : Config) (s : NodeState) (env : StepEnv)
    (c : Candidate) (evidence : FinalEvidence) (kind : Handoff)
    (escape : c.role = .escape) (approved : c.finalHandoff cfg s env evidence = some kind) :
    s.escapeCoverageOk cfg c.checked env.preflight = true := by
  cases covered : s.escapeCoverageOk cfg c.checked env.preflight
  · simp [Candidate.finalHandoff, escape, covered] at approved
  · rfl

end S25
