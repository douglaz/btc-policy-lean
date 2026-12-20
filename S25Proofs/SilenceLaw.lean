prelude
import S25Proofs.SilenceStep
import S25Proofs.ThresholdLaw

namespace S25

theorem Twin.policy {c c' : Config} {l r : NodeState} (twin : Twin c l r) (same : c.policy = c'.policy) :
    Twin c' l r := by
  have slack : c.policy.slack = c'.policy.slack := by rw [same]
  exact ⟨twin.erase, twin.intents, slack ▸ twin.slots, twin.unarmed, twin.leftFirst, twin.rightFirst⟩

theorem Guarded.policy {c c' : Config} {s : NodeState} (guarded : Guarded c s) (same : c.policy = c'.policy) :
    Guarded c' s := by
  unfold Guarded Dominated Candidate.close at guarded ⊢
  rw [← same]
  exact guarded

theorem stepLimit (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (limit : s.ledger.limit = cfg.policy.hotMaxWindow) :
    (Node.step cfg s env action).state.ledger.limit = cfg.policy.hotMaxWindow := by
  have keep : ∀ t : Transition Effect, (Node.commitLedger cfg s t).state.ledger.limit = cfg.policy.hotMaxWindow := by
    intro t
    unfold Node.commitLedger
    split
    · assumption
    · exact limit
  change (Node.commitLatches s ((Node.commitLedger cfg s _).state.retainFailedRelay _ _) _ action).ledger.limit = _
  rw [show ∀ (n : NodeState) e, (Node.commitLatches s n e action).ledger = n.ledger from fun _ _ => rfl,
    (retainFailedRelayPin _ _ _).limit]
  exact keep _

/-- Facts each run keeps for every member state. -/
def OneRun (fc : FederationConfig) (world : Federation) : Prop :=
  ∀ p ∈ world.states, ∀ c ∈ fc.nodes, Guarded c p.2 ∧ p.2.ledger.limit = c.policy.hotMaxWindow

def FedTwin (b : FederationConfig) (left right : Federation) : Prop :=
  ListRel (fun p q => p.1 = q.1 ∧ ∀ c ∈ b.nodes, Twin c p.2 q.2) left.states right.states ∧
    left.inTransit = right.inTransit ∧ left.observations = right.observations

theorem sealedPolicy (fc : FederationConfig) {c c' : Config} (mem : c ∈ fc.nodes) (mem' : c' ∈ fc.nodes) :
    c.policy = c'.policy := (fc.sealed c mem).trans (fc.sealed c' mem').symm

theorem oneRunInitial (fc : FederationConfig) : OneRun fc (Federation.initial fc) := by
  intro p mem c cMem
  obtain ⟨cfg, cfgMem, rfl⟩ := List.mem_map.mp mem
  refine ⟨fun armed => by simp [Node.initial] at armed, ?_⟩
  change cfg.policy.hotMaxWindow = c.policy.hotMaxWindow
  rw [sealedPolicy fc cfgMem cMem]

theorem oneRunApply (fc : FederationConfig) (world : Federation) (node : NodeId) (env : StepEnv)
    (action : Action) (inv : OneRun fc world) : OneRun fc (world.applyNode fc node env action) := by
  unfold Federation.applyNode
  cases chosen : fc.nodes.find? (fun c => c.member.node == node) with
  | none => exact inv
  | some cfg =>
    cases found : world.lookup node with
    | none => exact inv
    | some s =>
      have cfgMem := List.mem_of_find?_eq_some chosen
      intro p mem c cMem
      rcases collectStates world node _ p mem with old | rfl
      · exact inv p old c cMem
      · obtain ⟨guard, limit⟩ := inv _ (lookupMem found) cfg cfgMem
        have policy := sealedPolicy fc cfgMem cMem
        refine ⟨((stepSteady cfg s env action).guard guard).policy policy, ?_⟩
        rw [← policy]
        exact stepLimit cfg s env action limit

theorem oneRunStep (fc : FederationConfig) (world : Federation) (action : FederationAction)
    (inv : OneRun fc world) : OneRun fc (world.step fc action) := by
  cases action with
  | attempt node env action => exact oneRunApply fc world node env action inv
  | deliver index header token env =>
    simp only [Federation.step]
    split
    · exact inv
    · exact oneRunApply fc _ _ _ _ inv
  | extract key =>
    simp only [Federation.step]
    split <;> exact inv

theorem oneRun (fc : FederationConfig) (trace : List FederationAction) : OneRun fc (Federation.run fc trace) := by
  have fold : ∀ w, OneRun fc w → OneRun fc (trace.foldl (Federation.step fc) w) := by
    induction trace with
    | nil => exact fun _ h => h
    | cons a rest ih => exact fun w h => ih _ (oneRunStep fc w a h)
  exact fold _ (oneRunInitial fc)

theorem configCorrespond {a b : FederationConfig} (cfgs : ListRel ordinaryPinTwin a.nodes b.nodes) (node : NodeId) :
    (a.nodes.find? (fun c => c.member.node == node) = none ∧ b.nodes.find? (fun c => c.member.node == node) = none) ∨
      ∃ cl cr, a.nodes.find? (fun c => c.member.node == node) = some cl ∧
        b.nodes.find? (fun c => c.member.node == node) = some cr ∧ ordinaryPinTwin cl cr :=
  forall₂Find cfgs _ _ (fun x y twin => by rw [twin.2.1])

theorem lookupCorrespond {b : FederationConfig} {L R : Federation} (rel : FedTwin b L R) (node : NodeId) :
    (L.lookup node = none ∧ R.lookup node = none) ∨
      ∃ sl sr, L.lookup node = some sl ∧ R.lookup node = some sr ∧ ∀ c ∈ b.nodes, Twin c sl sr := by
  unfold Federation.lookup
  rcases forall₂Find rel.1 (fun p => p.1 == node) (fun p => p.1 == node) (fun x y pair => by simp only [pair.1]) with
    ⟨nl, nr⟩ | ⟨pl, pr, fl, fr, pair⟩
  · exact .inl ⟨by simp [nl], by simp [nr]⟩
  · exact .inr ⟨pl.2, pr.2, by simp [fl], by simp [fr], pair.2⟩

theorem applyNodeTwin {a b : FederationConfig} (cfgs : ListRel ordinaryPinTwin a.nodes b.nodes) {L R : Federation}
    (rel : FedTwin b L R) (oneL : OneRun a L) (oneR : OneRun b R) (node : NodeId) (env : StepEnv) (action : Action)
    (crossL : (L.applyNode a node env action).crossedCutoff = false)
    (crossR : (R.applyNode b node env action).crossedCutoff = false) :
    FedTwin b (L.applyNode a node env action) (R.applyNode b node env action) := by
  unfold Federation.applyNode at crossL crossR ⊢
  rcases configCorrespond cfgs node with ⟨nl, nr⟩ | ⟨cl, cr, fl, fr, twinCfg⟩
  · simp only [nl, nr]
    exact rel
  · rcases lookupCorrespond rel node with ⟨sl, sr⟩ | ⟨stl, str, gl, gr, pair⟩
    · simp only [fl, fr, sl, sr]
      exact rel
    · simp only [fl, fr, gl, gr, Id.run, idPure, Bool.or_eq_false_iff] at crossL crossR ⊢
      have clMem := List.mem_of_find?_eq_some fl
      have crMem := List.mem_of_find?_eq_some fr
      have policy : cl.policy = cr.policy := twinCfg.1
      obtain ⟨guardL, limitL⟩ := oneL _ (lookupMem gl) cl clMem
      obtain ⟨guardR, limitR⟩ := oneR _ (lookupMem gr) cr crMem
      have stepped := stepTwin twinCfg (pair cr crMem) env action (guardL.policy policy) guardR
        (by rw [← policy]; exact limitL) limitR (belowOfCutoff _ _ crossL.1.2) (belowOfCutoff _ _ crossR.1.2)
        (belowOfCutoff _ _ crossL.2) (belowOfCutoff _ _ crossR.2)
      refine ⟨?_, ?_, ?_⟩
      · refine forall₂Map rel.1 _ _ (fun p q same => ?_)
        simp only [same.1]
        split
        · refine ⟨rfl, fun c cMem => stepped.1.policy (sealedPolicy b crMem cMem)⟩
        · exact same
      · simp only [Federation.collect, rel.2.1, stepped.2.1, stepped.2.2]
      · simp only [Federation.collect, rel.2.2, stepped.2.2]

theorem fedStepTwin {a b : FederationConfig} (cfgs : ListRel ordinaryPinTwin a.nodes b.nodes) {L R : Federation}
    (rel : FedTwin b L R) (oneL : OneRun a L) (oneR : OneRun b R) (action : FederationAction)
    (crossL : (L.step a action).crossedCutoff = false) (crossR : (R.step b action).crossedCutoff = false) :
    FedTwin b (L.step a action) (R.step b action) := by
  cases action with
  | attempt node env action => exact applyNodeTwin cfgs rel oneL oneR node env action crossL crossR
  | deliver index header token env =>
    simp only [Federation.step] at crossL crossR ⊢
    rw [rel.2.1] at crossL ⊢
    split
    · exact rel
    · rename_i frame found
      simp only [found] at crossL crossR
      have rel' : FedTwin b { L with inTransit := R.inTransit.eraseIdx index }
          { R with inTransit := R.inTransit.eraseIdx index } := ⟨rel.1, rfl, rel.2.2⟩
      exact applyNodeTwin cfgs rel' oneL oneR _ env _ crossL crossR
  | extract key =>
    simp only [Federation.step]
    split <;> split <;> exact ⟨rel.1, rel.2.1, rel.2.2⟩

theorem ListRel.reflexive {α : Type} {R : α → α → Prop} (refl : ∀ a, R a a) : ∀ l : List α, ListRel R l l
  | [] => .nil
  | a :: rest => .cons (refl a) (ListRel.reflexive refl rest)

theorem Twin.refl (cfg : Config) (s : NodeState) : Twin cfg s s where
  erase := rfl
  intents := ListRel.reflexive (R := fun a b : HolderIntent => a.erase = b.erase) (fun _ => rfl) _
  slots := ListRel.reflexive (R := SlotTwin cfg.policy.slack s s) (fun _ => ⟨rfl, rfl, .inl rfl⟩) _
  unarmed := fun _ _ => rfl
  leftFirst := fun l r => by rw [l] at r; contradiction
  rightFirst := fun r l => by rw [r] at l; contradiction

theorem fedInitialTwin {a b : FederationConfig} (cfgs : ListRel ordinaryPinTwin a.nodes b.nodes) :
    FedTwin b (Federation.initial a) (Federation.initial b) := by
  refine ⟨?_, rfl, rfl⟩
  refine forall₂Map cfgs _ _ (fun cl cr twinCfg => ⟨by rw [twinCfg.2.1], fun c _ => ?_⟩)
  have same : Node.initial cl = Node.initial cr := by rw [twinCfg.eq]; rfl
  simp only [same]
  exact Twin.refl c _

theorem fedTwinRun {a b : FederationConfig} (cfgs : ListRel ordinaryPinTwin a.nodes b.nodes)
    (trace : List FederationAction) (leftBelow : (Federation.run a trace).crossedCutoff = false)
    (rightBelow : (Federation.run b trace).crossedCutoff = false) :
    FedTwin b (Federation.run a trace) (Federation.run b trace) := by
  rw [← List.reverse_reverse trace] at leftBelow rightBelow ⊢
  generalize trace.reverse = rev at leftBelow rightBelow ⊢
  induction rev with
  | nil => exact fedInitialTwin cfgs
  | cons next rest ih =>
    simp only [List.reverse_cons, runSnoc] at leftBelow rightBelow ⊢
    have earlier : ∀ (fc : FederationConfig) (w : Federation), (w.step fc next).crossedCutoff = false →
        w.crossedCutoff = false := by
      intro fc w after
      cases crossed : w.crossedCutoff
      · rfl
      · rw [stepKeepsCutoff fc w next crossed] at after
        contradiction
    exact fedStepTwin cfgs (ih (earlier _ _ leftBelow) (earlier _ _ rightBelow)) (oneRun a _) (oneRun b _) next
      leftBelow rightBelow

theorem law1 (a b : FederationConfig) : Law1 a b := by
  intro cfgs schedule left right leftBelow rightBelow
  exact (fedTwinRun cfgs schedule leftBelow rightBelow).2.2


/-- L1 against an adaptive observer that picks each next input from the observations so far. -/
theorem law1Adaptive (a b : FederationConfig) (cfgs : ListRel ordinaryPinTwin a.nodes b.nodes)
    (observer : AdaptiveObserver) (fuel : Nat)
    (leftBelow : (runAdaptive a observer fuel (Federation.initial a)).crossedCutoff = false)
    (rightBelow : (runAdaptive b observer fuel (Federation.initial b)).crossedCutoff = false) :
    (runAdaptive a observer fuel (Federation.initial a)).observations =
      (runAdaptive b observer fuel (Federation.initial b)).observations :=
  adaptiveObservationsFromUnwinding a b observer (fun L R => FedTwin b L R ∧ OneRun a L ∧ OneRun b R)
    (fun _ _ action ⟨rel, oneL, oneR⟩ crossL crossR =>
      ⟨fedStepTwin cfgs rel oneL oneR action crossL crossR, oneRunStep a _ action oneL, oneRunStep b _ action oneR⟩)
    (fun _ _ related => related.1.2.2) fuel _ _ ⟨fedInitialTwin cfgs, oneRunInitial a, oneRunInitial b⟩
    leftBelow rightBelow

end S25
