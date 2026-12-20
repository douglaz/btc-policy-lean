prelude
import S25Proofs.SilenceIngress
import S25Proofs.SilenceRelease

namespace S25

theorem TwinT.map {cfg : Config} {l r : Transition α} (twin : TwinT cfg l r) (f : α → Effect) :
    TwinT cfg (l.mapEffects f) (r.mapEffects f) := ⟨twin.1, twin.2.1, by simp only [Transition.mapEffects, twin.2.2]⟩

theorem TwinT.drop {cfg : Config} {l r : Transition Empty} (twin : TwinT cfg l r) :
    TwinT cfg (l.withoutEffects : Transition β) r.withoutEffects := ⟨twin.1, twin.2.1, rfl⟩

theorem Calm.retire {cfg : Config} {s : NodeState} {now : Nat} (calm : Calm cfg s now) (v : ChainView) :
    Calm cfg (s.retirementPass v) now :=
  ⟨Below.pin (retirementPin s v) calm.below, (retirementPin s v).steady.guard calm.guarded⟩

theorem acquirePlainTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (token : SpendToken) :
    TwinT cfg (l.acquire cfg token) (r.acquire cfg token) := by
  have tokens : l.inFlightTokens = r.inFlightTokens := twin.field NodeState.inFlightTokens (fun _ => rfl)
  have signing : l.refusesSigning = r.refusesSigning := twin.field NodeState.refusesSigning (fun _ => rfl)
  unfold NodeState.acquire
  rw [signing, tokens]
  simp only
  repeat' split
  all_goals first
    | exact refuseTwin twin _ _
    | exact ⟨twin.update (congrArg (fun e : NodeState => ({ e with inFlightTokens := token :: r.inFlightTokens } :
          NodeState)) twin.erase) rfl rfl rfl rfl rfl rfl rfl rfl, rfl, rfl⟩

theorem runTwin {cl cr : Config} (twinCfg : ordinaryPinTwin cl cr) {l r : NodeState} (twin : Twin cr l r)
    (env : StepEnv) (action : Action) (calmL : Calm cr l env.nowEff) (calmR : Calm cr r env.nowEff)
    (afterL : Below (Node.run cl l env action).state
      (env.registrationSample (Node.run cl l env action).state).nowEff)
    (afterR : Below (Node.run cr r env action).state
      (env.registrationSample (Node.run cr r env action).state).nowEff) :
    TwinT cr (Node.run cl l env action) (Node.run cr r env action) := by
  have same := twinCfg.eq
  cases action with
  | acquireSpendToken t =>
    rw [same]
    change TwinT cr (l.acquire cr t).withoutEffects (r.acquire cr t).withoutEffects
    exact (acquirePlainTwin twin t).drop
  | releaseSpendToken t => exact ⟨releaseTokenTwin twin t, rfl, rfl⟩
  | ingressSpend token req =>
    simp only [Node.run] at afterL afterR ⊢
    split
    · exact refuseTwin twin _ _
    · rename_i sign
      simp only [sign, Transition.mapEffects] at afterL afterR
      exact (ingressSpendTwin twinCfg twin env token req afterL afterR).map _
  | ingressRefresh req =>
    rw [same] at afterL ⊢
    change TwinT cr ((l.ingressRefresh cr env req).mapEffects _) ((r.ingressRefresh cr env req).mapEffects _)
    change Below (l.ingressRefresh cr env req).state
      (env.registrationSample (l.ingressRefresh cr env req).state).nowEff at afterL
    exact (ingressRefreshTwin twin env req afterL afterR).map _
  | rulingSpend token req phase =>
    cases phase
    · have eq : l.beginRuling cl env token req = l.beginRuling cr env token req := by rw [same]; rfl
      simp only [Node.run, Node.runRelay, eq]
      exact (beginRulingTwin twin env token req).map _
    · exact (endRulingTwin twinCfg twin env token req false afterL afterR).map _
    · exact (endRulingTwin twinCfg twin env token req true afterL afterR).map _
  | completeAlternate claim unwind =>
    have eq : l.completeAlternate cl env claim unwind = l.completeAlternate cr env claim unwind := by
      rw [same]
      rfl
    simp only [Node.run, Node.runRelay, eq]
    exact (completeAlternateTwin twin env claim unwind).drop
  | receiveRelay header req token =>
    have check : l.checkChannel cl env header = l.checkChannel cr env header := by rw [same]; rfl
    simp only [Node.run, Node.runRelay, check] at afterL afterR ⊢
    rcases checkChannelTwin twin env header with ⟨tl, tr, el, er, pair⟩ | ⟨nl, nr, ol, or, pair⟩
    · simp only [el, er, pair.2.1]
      split
      · have eq : tl.state.staleRelay cl env header req token =
            tl.state.staleRelay cr env header req token := by rw [same]; rfl
        rw [eq]
        exact (staleRelayTwin pair.1 env header req token).drop
      · exact pair.drop
    · rw [ol] at afterL ⊢
      rw [or] at afterR ⊢
      simp only [Transition.mapEffects] at afterL afterR
      exact (receiveRelayTwin twinCfg pair env header.peer req token afterL afterR).map _
  | deadlineTick => exact ⟨twin.keep (congrArg (fun e : NodeState => e.deadlineTick env) twin.erase), rfl, rfl⟩
  | poisonLatch => exact ⟨twin, rfl, rfl⟩
  | authorizePartial member mode =>
    rw [same]
    change TwinT cr (((l.retirementPass env.preflight).authorize cr env member mode).mapEffects _)
      (((r.retirementPass env.preflight).authorize cr env member mode).mapEffects _)
    exact (authorizeTwin (retirementTwin twin _) env (calmL.retire _) (calmR.retire _) member mode).map _
  | dispatchPartial id => exact (dispatchTwin twin env id).map _
  | dispatchRelay nonce => exact (dispatchRelayTwin twin env nonce).map _
  | receivePartial header msg =>
    rw [same]
    change TwinT cr (match l.checkChannel cr env header with
      | .ok next => (next.storePartial cr env header.peer msg).withoutEffects
      | .error refusal => refusal.withoutEffects) _
    simp only [Node.run]
    rcases checkChannelTwin twin env header with ⟨tl, tr, el, er, pair⟩ | ⟨nl, nr, ol, or, pair⟩
    · rw [el, er]
      exact pair.drop
    · rw [ol, or]
      have pinL := ((checkChannelPin cr l env header).1 nl ol)
      have pinR := ((checkChannelPin cr r env header).1 nr or)
      exact (storePartialTwin pair env (Below.pin pinL calmL.below) (Below.pin pinR calmR.below)
        header.peer msg).drop
  | proposeAssemble member =>
    rw [same]
    change TwinT cr (l.propose cr env member).withoutEffects (r.propose cr env member).withoutEffects
    exact (proposeTwin twin env calmL calmR member).drop
  | handoffEffect id =>
    rw [same]
    change TwinT cr (((l.retirementPass env.preflight).handoff cr env id).mapEffects _)
      (((r.retirementPass env.preflight).handoff cr env id).mapEffects _)
    exact (handoffTwin (retirementTwin twin _) env (calmL.retire _) (calmR.retire _) id).map _
  | observeSettlement tx =>
    rw [same]
    change TwinT cr (l.settle cr env tx).withoutEffects (r.settle cr env tx).withoutEffects
    exact (settleTwin twin env tx).drop
  | prunePass =>
    rw [same]
    change TwinT cr ⟨(l.retirementPass env.preflight).prune cr env, .ok, []⟩
      ⟨(r.retirementPass env.preflight).prune cr env, .ok, []⟩
    exact ⟨pruneTwin (retirementTwin twin _) env (calmL.retire _).below (calmR.retire _).below, rfl, rfl⟩
  | recordAlert tx point script =>
    rw [same]
    change TwinT cr (l.recordWatch cr env tx point script).withoutEffects
      (r.recordWatch cr env tx point script).withoutEffects
    exact (recordWatchTwin twin env tx point script).drop
  | pending => exact ⟨twin, rfl, rfl⟩
  | events since => exact ⟨twin, rfl, rfl⟩
  | health => exact ⟨twin, rfl, rfl⟩

theorem registrationEffective (input : StepEnv) (s t : NodeState) :
    ((input.effective s).registrationSample t).nowEff = (input.registrationSample t).nowEff := by
  cases h : input.registration <;> simp [StepEnv.registrationSample, StepEnv.effective, h]

theorem commitLatchesTwin {cfg : Config} {l r nl nr : NodeState} (twin : Twin cfg l r) (next : Twin cfg nl nr)
    (env : StepEnv) (action : Action) (belowL : Below l env.nowEff) (belowR : Below r env.nowEff)
    (armedL : l.armed = true → nl.armed = true) (armedR : r.armed = true → nr.armed = true) :
    Twin cfg (Node.commitLatches l nl env action) (Node.commitLatches r nr env action) := by
  have locked : l.lockedDown = r.lockedDown := twin.field NodeState.lockedDown (fun _ => rfl)
  have poisoned : l.poisoned = r.poisoned := twin.field NodeState.poisoned (fun _ => rfl)
  have cutL : l.cutoff env.nowEff = false := by
    unfold NodeState.cutoff
    cases a : l.armed
    · rfl
    · have := belowL a; simp only [Bool.true_and, decide_eq_false_iff_not]; omega
  have cutR : r.cutoff env.nowEff = false := by
    unfold NodeState.cutoff
    cases a : r.armed
    · rfl
    · have := belowR a; simp only [Bool.true_and, decide_eq_false_iff_not]; omega
  have armed : ∀ (s n : NodeState), (s.armed = true → n.armed = true) → (s.armed || n.armed) = n.armed := by
    intro s n imp
    cases h : s.armed
    · rfl
    · rw [imp h]; rfl
  refine next.update ?_ rfl rfl rfl rfl (armed l nl armedL) (armed r nr armedR) rfl rfl
  unfold Node.commitLatches
  rw [cutL, cutR, locked, poisoned]
  exact congrArg (fun e : NodeState =>
    ({ e with lockedDown := _, poisoned := _, inFlightTokens := action.finishedChannelTokens e } : NodeState))
    next.erase

theorem retainFailedRelayTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (effects : List Effect) : Twin cfg (l.retainFailedRelay env effects) (r.retainFailedRelay env effects) := by
  have journal : l.effectJournal = r.effectJournal := twin.field NodeState.effectJournal (fun _ => rfl)
  unfold NodeState.retainFailedRelay
  simp only [journal]
  repeat' split
  all_goals first
    | exact twin
    | exact twin.update (congrArg (fun e : NodeState => ({ e with effectJournal := _ } : NodeState)) twin.erase)
        rfl rfl rfl rfl rfl rfl rfl rfl

theorem commitLedgerKeeps (cfg : Config) (s : NodeState) (t : Transition Effect)
    (limit : t.state.ledger.limit = cfg.policy.hotMaxWindow) : Node.commitLedger cfg s t = t := by
  unfold Node.commitLedger
  simp [limit]

theorem retainCoord (s : NodeState) (env : StepEnv) (effects : List Effect) :
    (s.retainFailedRelay env effects).coordHighWater = s.coordHighWater := by
  unfold NodeState.retainFailedRelay
  simp only
  repeat' split
  all_goals rfl

theorem latchBelow {l n : NodeState} {env : StepEnv} {action : Action} {now : Nat}
    (below : Below (Node.commitLatches l n env action) now) : Below n now := by
  intro a
  have := below (by change (l.armed || n.armed) = true; rw [a, Bool.or_true])
  exact this

theorem latchedBody {cfg : Config} {l r nl nr : NodeState} (twin : Twin cfg l r) (next : Twin cfg nl nr)
    (env : StepEnv) (action : Action) (belowL : Below l env.nowEff) (belowR : Below r env.nowEff)
    (armedL : l.armed = true → nl.armed = true) (armedR : r.armed = true → nr.armed = true) (reply : PublicReply) :
    Node.projectedBody (Node.commitLatches l nl env action) env reply action =
      Node.projectedBody (Node.commitLatches r nr env action) env reply action :=
  (commitLatchesTwin twin next env action belowL belowR armedL armedR).field
    (fun s => Node.projectedBody s env reply action) (fun _ => rfl)

theorem stepTwin {cl cr : Config} (twinCfg : ordinaryPinTwin cl cr) {l r : NodeState} (twin : Twin cr l r)
    (input : StepEnv) (action : Action) (guardL : Guarded cr l) (guardR : Guarded cr r)
    (limitL : l.ledger.limit = cr.policy.hotMaxWindow) (limitR : r.ledger.limit = cr.policy.hotMaxWindow)
    (beforeL : Below l (input.effective l).nowEff) (beforeR : Below r (input.effective r).nowEff)
    (afterL : Below (Node.step cl l input action).state
      (input.registrationSample (Node.step cl l input action).state).nowEff)
    (afterR : Below (Node.step cr r input action).state
      (input.registrationSample (Node.step cr r input action).state).nowEff) :
    Twin cr (Node.step cl l input action).state (Node.step cr r input action).state ∧
      (Node.step cl l input action).effects = (Node.step cr r input action).effects ∧
      (Node.step cl l input action).obs = (Node.step cr r input action).obs := by
  have policy : cl.policy = cr.policy := twinCfg.1
  have member : cl.member = cr.member := twinCfg.2.1
  have envEq : input.effective l = input.effective r := twin.field (fun s => input.effective s) (fun _ => rfl)
  have poisoned : l.poisoned = r.poisoned := twin.field NodeState.poisoned (fun _ => rfl)
  rw [envEq] at beforeL
  have calmL : Calm cr l (input.effective r).nowEff := ⟨beforeL, guardL⟩
  have calmR : Calm cr r (input.effective r).nowEff := ⟨beforeR, guardR⟩
  have stL := runSteady cl l (input.effective r) action
  have stR := runSteady cr r (input.effective r) action
  have limL : (Node.run cl l (input.effective r) action).state.ledger.limit = cl.policy.hotMaxWindow := by
    rcases stL.limit with h | h
    · rw [h, limitL, policy]
    · exact h
  have limR : (Node.run cr r (input.effective r) action).state.ledger.limit = cr.policy.hotMaxWindow := by
    rcases stR.limit with h | h
    · rw [h, limitR]
    · exact h
  revert afterL afterR
  unfold Node.step Node.stepWith
  simp only [envEq, poisoned, policy, member]
  split
  · intro _ _
    have limit' : l.ledger.limit = cl.policy.hotMaxWindow := by rw [limitL, policy]
    have armedKeep : ∀ (s : NodeState) (env : StepEnv), s.armed = true → (s.retainFailedRelay env []).armed = true :=
      fun s env a => by rw [(retainFailedRelayPin _ _ _).armed]; exact a
    split
    · rw [commitLedgerKeeps cl l _ limit', commitLedgerKeeps cr r _ limitR]
      have pair := retainFailedRelayTwin (releaseTokenTwin twin ‹SpendToken›) (input.effective r) []
      have keepL : l.armed = true → ((l.releaseToken ‹SpendToken›).retainFailedRelay (input.effective r) []).armed = true :=
        fun a => by rw [(retainFailedRelayPin _ _ _).armed]; exact a
      have keepR : r.armed = true → ((r.releaseToken ‹SpendToken›).retainFailedRelay (input.effective r) []).armed = true :=
        fun a => by rw [(retainFailedRelayPin _ _ _).armed]; exact a
      refine ⟨commitLatchesTwin twin pair (input.effective r) _ calmL.below calmR.below keepL keepR, rfl, ?_⟩
      rw [latchedBody twin pair (input.effective r) _ calmL.below calmR.below keepL keepR]
    · rw [commitLedgerKeeps cl l _ limit', commitLedgerKeeps cr r _ limitR]
      have pair := retainFailedRelayTwin twin (input.effective r) []
      refine ⟨commitLatchesTwin twin pair (input.effective r) _ calmL.below calmR.below
        (armedKeep _ _) (armedKeep _ _), rfl, ?_⟩
      rw [latchedBody twin pair (input.effective r) _ calmL.below calmR.below (armedKeep _ _) (armedKeep _ _)]
  · intro afterL afterR
    rw [commitLedgerKeeps cl l _ limL] at afterL ⊢
    rw [commitLedgerKeeps cr r _ limR] at afterR ⊢
    have runBelow : ∀ (s : NodeState) (t : Transition Effect), (s.armed = true → t.state.armed = true) →
        Below (Node.commitLatches s (t.state.retainFailedRelay (input.effective r) t.effects)
          (input.effective r) action) (input.registrationSample (Node.commitLatches s
            (t.state.retainFailedRelay (input.effective r) t.effects) (input.effective r) action)).nowEff →
        Below t.state ((input.effective r).registrationSample t.state).nowEff := by
      intro s t step below
      have pin := retainFailedRelayPin t.state (input.effective r) t.effects
      have kept := Below.ofPin pin (latchBelow below)
      rw [registrationEffective, registrationNow input (retainCoord t.state (input.effective r) t.effects).symm]
      exact kept
    have runPair := runTwin twinCfg twin (input.effective r) action calmL calmR
      (runBelow l _ stL.armed afterL) (runBelow r _ stR.armed afterR)
    have relay := retainFailedRelayTwin runPair.1 (input.effective r) (Node.run cl l (input.effective r) action).effects
    rw [runPair.2.2] at relay
    have latched := commitLatchesTwin twin relay (input.effective r) action calmL.below calmR.below
      (fun a => by rw [(retainFailedRelayPin _ _ _).armed]; exact stL.armed a)
      (fun a => by rw [(retainFailedRelayPin _ _ _).armed]; exact stR.armed a)
    rw [runPair.2.2]
    refine ⟨latched, rfl, ?_⟩
    rw [runPair.2.1]
    rw [latched.field (fun s => Node.projectedBody s (input.effective r)
      ((Node.run cr r (input.effective r) action).reply.publicView cr.policy (input.effective r) action) action) (fun _ => rfl)]

end S25
