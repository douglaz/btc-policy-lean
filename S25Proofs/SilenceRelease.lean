prelude
import S25Proofs.Silence

namespace S25

/-- Both runs are below the cutoff at `now` with their Hot candidates capped. -/
structure Calm (cfg : Config) (s : NodeState) (now : Nat) : Prop where
  below : Below s now
  guarded : Guarded cfg s

theorem Calm.dominated {cfg : Config} {s : NodeState} {now : Nat} (calm : Calm cfg s now)
    (armed : s.armed = true) : Dominated cfg s :=
  (calm.guarded armed).resolve_left (calm.below.notLatched armed)

theorem hotBlocked {cfg : Config} {s : NodeState} {now : Nat} (calm : Calm cfg s now) (armed : s.armed = true)
    (c : Candidate) (mem : c ∈ s.candidates) (hot : c.role = .hot) (fresh : c.wasBroadcast = false)
    (window : max s.ratchet now ≤ c.close cfg) : now < c.fireAt := by
  have cap := calm.dominated armed c mem hot fresh (Nat.le_trans (Nat.le_max_left _ _) window)
  have := calm.below armed
  omega

theorem eligibleTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (calmL : Calm cfg l env.nowEff) (calmR : Calm cfg r env.nowEff) (c : Candidate) (mem : c ∈ l.candidates)
    (checkHold : Bool) : c.eligible cfg l env checkHold = c.eligible cfg r env checkHold := by
  have memR : c ∈ r.candidates := twin.candidates ▸ mem
  have poisoned : l.poisoned = r.poisoned := twin.field NodeState.poisoned (fun _ => rfl)
  have locked : l.lockedDown = r.lockedDown := twin.field NodeState.lockedDown (fun _ => rfl)
  have ratchet := twin.ratchet
  have sub : l.subordinated env.nowEff = r.subordinated env.nowEff :=
    twin.field (fun s => s.subordinated env.nowEff) (fun _ => rfl)
  unfold Candidate.eligible
  rw [poisoned]
  cases role : c.role
  · have blocked : ∀ x y : NodeState, x.ratchet = y.ratchet → x.armed = true → Calm cfg x env.nowEff →
        c ∈ x.candidates → (!c.wasBroadcast && decide (c.fireAt ≤ env.nowEff) &&
          decide (max y.ratchet env.nowEff ≤ c.close cfg)) = false := by
      intro x y rt armed calm m
      cases fresh : c.wasBroadcast
      · by_cases window : max y.ratchet env.nowEff ≤ c.close cfg
        · have := hotBlocked calm armed c m role fresh (rt ▸ window)
          have early : decide (c.fireAt ≤ env.nowEff) = false := by simp only [decide_eq_false_iff_not]; omega
          simp [early]
        · simp [window]
      · rfl
    have shape : ∀ x : NodeState, (!x.lockedDown && !x.armed && !c.terminal && !c.wasBroadcast &&
        decide (c.fireAt ≤ env.nowEff) && decide (max x.ratchet env.nowEff ≤ c.close cfg) &&
        (!checkHold || c.holdMature cfg env.nowMono)) =
        ((!x.lockedDown && !x.armed && !c.terminal) && (!c.wasBroadcast && decide (c.fireAt ≤ env.nowEff) &&
          decide (max x.ratchet env.nowEff ≤ c.close cfg)) && (!checkHold || c.holdMature cfg env.nowMono)) := by
      intro x; simp only [Bool.and_assoc]
    simp only [shape]
    cases la : l.armed <;> cases ra : r.armed
    · simp only [locked, ratchet]
    · rw [blocked r l ratchet.symm ra calmR memR]
      simp
    · rw [blocked l r ratchet la calmL mem]
      simp
    · simp
  · have off : ∀ s : NodeState, Below s env.nowEff →
        (s.armed && (s.selectedSlot c).any SelectedSlot.duress && decide (s.overlayDeadline ≤ env.nowEff) &&
          decide (env.nowEff ≤ s.overlayDeadline + cfg.policy.slack)) = false := by
      intro s below
      cases armed : s.armed
      · rfl
      · have := below armed
        have late : decide (s.overlayDeadline ≤ env.nowEff) = false := by
          simp only [decide_eq_false_iff_not]; omega
        simp [late]
    dsimp only
    rw [off l calmL.below, off r calmR.below]
  · dsimp only
    simp only [locked, sub]

theorem selectedMaterialsTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) :
    l.selectedMaterials = r.selectedMaterials := by
  unfold NodeState.selectedMaterials
  have accepted : l.retainedHistory = r.retainedHistory := twin.field NodeState.retainedHistory (fun _ => rfl)
  rw [accepted]
  congr 1
  funext c
  rw [forall₂Any twin.slots (fun slot => slot.escapeId == c.commitId) (fun slot => slot.escapeId == c.commitId)
    (fun a b rel => by simp only [rel.1])]

theorem retirementTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (v : ChainView) :
    Twin cfg (l.retirementPass v) (r.retirementPass v) := by
  have materials := selectedMaterialsTwin twin
  have poisoned : l.poisoned = r.poisoned := twin.field NodeState.poisoned (fun _ => rfl)
  have check : l.checkRetirement v = r.checkRetirement v := by
    funext e
    unfold NodeState.checkRetirement
    rw [materials]
    have h : l.retainedHistory = r.retainedHistory := twin.field NodeState.retainedHistory (fun _ => rfl)
    have j : l.effectJournal = r.effectJournal := twin.field NodeState.effectJournal (fun _ => rfl)
    rw [h, j]
  unfold NodeState.retirementPass
  rw [poisoned, check]
  split
  · exact twin
  · have h : l.retainedHistory = r.retainedHistory := twin.field NodeState.retainedHistory (fun _ => rfl)
    rw [h]
    exact twin.update (by
      rw [NodeState.eraseEq twin.erase]
      rfl) rfl rfl rfl rfl rfl rfl rfl rfl

theorem Calm.pins {cfg : Config} {l r : NodeState} {now : Nat} (twin : Twin cfg l r) (calm : Calm cfg l now) :
    Calm cfg { r with
      armed := l.armed
      overlayDeadline := l.overlayDeadline
      selectedSlots := l.selectedSlots
      intents := l.intents } now :=
  NodeState.eraseEq twin.erase ▸ calm

theorem escapeIneligible {cfg : Config} {s : NodeState} (env : StepEnv) (below : Below s env.nowEff)
    (c : Candidate) (escape : c.role = .escape) (checkHold : Bool) : c.eligible cfg s env checkHold = false := by
  unfold Candidate.eligible
  simp only [escape]
  cases armed : s.armed
  · simp
  · have := below armed
    have late : decide (s.overlayDeadline ≤ env.nowEff) = false := by simp only [decide_eq_false_iff_not]; omega
    simp [late]

theorem roleBeq (a b : Role) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl

theorem authorizeTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (calmL : Calm cfg l env.nowEff) (calmR : Calm cfg r env.nowEff) (member : Digest) (mode : PartialMode) :
    TwinT cfg (l.authorize cfg env member mode) (r.authorize cfg env member mode) := by
  have base := twin.withPins
  have calmL := calmL.pins twin
  rw [NodeState.etaPins r] at calmR
  generalize hL : l.authorize cfg env member mode = A
  generalize hR : r.authorize cfg env member mode = B
  rw [NodeState.eraseEq twin.erase] at hL
  rw [NodeState.etaPins r] at hR
  unfold NodeState.authorize at hL hR
  simp only [Id.run, idPure, NodeState.reservedRelayBytes] at hL hR
  split at hL
  · subst hL; simp only [*, ite_true] at hR; subst hR; exact refuseTwin base _ _
  · rename_i healthy
    simp only [healthy, ite_false, Bool.false_eq_true] at hL hR
    unfold Candidate.find at hL hR
    split at hL
    · rename_i c found
      simp only [found] at hR
      have mem := List.mem_of_find?_eq_some found
      rw [eligibleTwin base env calmL calmR c mem] at hL
      cases role : c.role
      · simp only [Candidate.releaseEvidence, Candidate.originalDeadline, Candidate.ordinaryGround, role,
          NodeState.hasProvenance, NodeState.commitPartialAuthority, Id.run, idPure, roleBeq, decide_true, decide_false, reduceCtorEq, Bool.false_and,
          Bool.false_eq_true, ite_false] at hL hR
        repeat' split at hL
        all_goals
          subst hL
          simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
          subst hR
        all_goals first
          | exact refuseTwin base _ _
          | exact ⟨base.keep, rfl, rfl⟩
      · simp only [escapeIneligible env calmR.below c role, Bool.not_false, ite_true] at hL hR
        subst hL hR
        exact refuseTwin base _ _
      · simp only [Candidate.releaseEvidence, Candidate.originalDeadline, Candidate.ordinaryGround, role,
          NodeState.hasProvenance, NodeState.commitPartialAuthority, Id.run, idPure, roleBeq, decide_true, decide_false, reduceCtorEq, Bool.false_and,
          Bool.false_eq_true, ite_false] at hL hR
        repeat' split at hL
        all_goals
          subst hL
          simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
          subst hR
        all_goals first
          | exact refuseTwin base _ _
          | exact ⟨base.keep, rfl, rfl⟩
    · subst hL; simp only [*] at hR; subst hR; exact refuseTwin base _ _

theorem proposeTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (calmL : Calm cfg l env.nowEff) (calmR : Calm cfg r env.nowEff) (member : Digest) :
    TwinT cfg (l.propose cfg env member) (r.propose cfg env member) := by
  have base := twin.withPins
  have calmL := calmL.pins twin
  rw [NodeState.etaPins r] at calmR
  generalize hL : l.propose cfg env member = A
  generalize hR : r.propose cfg env member = B
  rw [NodeState.eraseEq twin.erase] at hL
  rw [NodeState.etaPins r] at hR
  unfold NodeState.propose at hL hR
  simp only [Id.run, idPure] at hL hR
  unfold Candidate.find at hL hR
  split at hL
  · rename_i c found
    simp only [found] at hR
    have mem := List.mem_of_find?_eq_some found
    rw [eligibleTwin base env calmL calmR c mem] at hL
    cases role : c.role
    · simp only [Candidate.finalHandoff, Candidate.ordinaryGround, role, NodeState.finalize] at hL hR
      repeat' split at hL
      all_goals
        subst hL
        simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
        subst hR
      all_goals first
        | exact refuseTwin base _ _
        | exact ⟨base.keep, rfl, rfl⟩
    · simp only [escapeIneligible env calmR.below c role, Bool.not_false, ite_true] at hL hR
      subst hL hR
      exact refuseTwin base _ _
    · simp only [Candidate.finalHandoff, Candidate.ordinaryGround, role, NodeState.finalize] at hL hR
      repeat' split at hL
      all_goals
        subst hL
        simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
        subst hR
      all_goals first
        | exact refuseTwin base _ _
        | exact ⟨base.keep, rfl, rfl⟩
  · subst hL; simp only [*] at hR; subst hR; exact refuseTwin base _ _

theorem updateCandidateTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (id : Digest)
    (f : Candidate → Candidate) : Twin cfg (l.updateCandidate id f) (r.updateCandidate id f) :=
  twin.update (congrArg (fun e : NodeState => e.updateCandidate id f) twin.erase) rfl rfl rfl rfl rfl rfl rfl rfl

theorem handoffTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (calmL : Calm cfg l env.nowEff) (calmR : Calm cfg r env.nowEff) (id : Nat) :
    TwinT cfg (l.handoff cfg env id) (r.handoff cfg env id) := by
  have base := twin.withPins
  have calmL := calmL.pins twin
  rw [NodeState.etaPins r] at calmR
  generalize hL : l.handoff cfg env id = A
  generalize hR : r.handoff cfg env id = B
  rw [NodeState.eraseEq twin.erase] at hL
  rw [NodeState.etaPins r] at hR
  unfold NodeState.handoff at hL hR
  simp only [Id.run, idPure] at hL hR
  split at hL
  · subst hL; simp only [*, ite_true] at hR; subst hR; exact refuseTwin base _ _
  · rename_i healthy
    simp only [healthy, ite_false, Bool.false_eq_true] at hL hR
    split at hL
    · rename_i proposal found
      simp only [found] at hL hR
      unfold Candidate.find at hL hR
      split at hL
      · rename_i c foundC
        simp only [foundC] at hR
        have mem := List.mem_of_find?_eq_some foundC
        rw [eligibleTwin base env calmL calmR c mem] at hL
        cases role : c.role
        · simp only [Candidate.finalHandoff, Candidate.ordinaryGround, role, NodeState.hasProvenance, roleBeq,
            decide_true, decide_false, reduceCtorEq, Bool.false_and,
            ite_true] at hL hR
          repeat' split at hL
          all_goals
            subst hL
            simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
            subst hR
          all_goals first
            | exact refuseTwin base _ _
            | exact ⟨base.keep, rfl, rfl⟩
            | exact ⟨updateCandidateTwin base.keep _ _, rfl, rfl⟩
        · simp only [escapeIneligible env calmR.below c role, Bool.not_false, ite_true, Bool.or_true] at hL hR
          subst hL hR
          exact refuseTwin base _ _
        · simp only [Candidate.finalHandoff, Candidate.ordinaryGround, role, NodeState.hasProvenance, roleBeq,
            decide_true, decide_false, reduceCtorEq, Bool.false_eq_true, ite_false,
            Bool.true_and] at hL hR
          repeat' split at hL
          all_goals
            subst hL
            simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
            subst hR
          all_goals first
            | exact refuseTwin base _ _
            | exact ⟨base.keep, rfl, rfl⟩
            | exact ⟨updateCandidateTwin base.keep _ _, rfl, rfl⟩
      · subst hL; simp only [*] at hR; subst hR; exact refuseTwin base _ _
    · subst hL; simp only [*] at hR; subst hR; exact refuseTwin base _ _

theorem dispatchTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv) (id : Nat) :
    TwinT cfg (l.dispatch env id) (r.dispatch env id) := by
  have base := twin.withPins
  generalize hL : l.dispatch env id = A
  generalize hR : r.dispatch env id = B
  rw [NodeState.eraseEq twin.erase] at hL
  rw [NodeState.etaPins r] at hR
  unfold NodeState.dispatch at hL hR
  simp only [Id.run, idPure] at hL hR
  repeat' split at hL
  all_goals
    subst hL
    simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
    subst hR
  all_goals first | exact refuseTwin base _ _ | exact ⟨base.keep, rfl, rfl⟩

theorem markRelayedTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r)
    (row : RelayReservation) : Twin cfg (l.markRelayed row) (r.markRelayed row) := by
  have journal := twin.field NodeState.effectJournal (fun _ => rfl)
  by_cases reserved : l.effectJournal.relays.contains row = true
  · have right : r.effectJournal.relays.contains row = true := journal ▸ reserved
    simp only [NodeState.markRelayed, reserved, right, ite_true]
    exact twin.intentsChange twin.erase
      (forall₂Map twin.intents _ _ (fun a b same => by rw [HolderIntent.eraseEq same]; split <;> rfl))
      rfl rfl rfl rfl rfl rfl
  · have right : ¬ r.effectJournal.relays.contains row = true := journal ▸ reserved
    simpa only [NodeState.markRelayed, reserved, right, Bool.false_eq_true, ite_false] using twin

theorem releaseRelayTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r)
    (row : RelayReservation) (handedOff : Bool) : Twin cfg (l.releaseRelay row handedOff) (r.releaseRelay row handedOff) := by
  have erased := congrArg (fun s : NodeState => { s with effectJournal :=
    { s.effectJournal with relays := s.effectJournal.relays.filter (· != row) } }) twin.erase
  refine twin.intentsChange erased ?_ rfl rfl rfl rfl rfl rfl
  have journal := twin.field NodeState.effectJournal (fun _ => rfl)
  simp only [journal]
  split
  · exact forall₂Map twin.intents _ _ (fun a b same => by rw [HolderIntent.eraseEq same]; split <;> rfl)
  · exact twin.intents

theorem dispatchRelayTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv) (nonce : Nonce) :
    TwinT cfg (l.dispatchRelay env nonce) (r.dispatchRelay env nonce) := by
  have base := twin.withPins
  generalize hL : l.dispatchRelay env nonce = A
  generalize hR : r.dispatchRelay env nonce = B
  rw [NodeState.eraseEq twin.erase] at hL
  rw [NodeState.etaPins r] at hR
  unfold NodeState.dispatchRelay at hL hR
  simp only at hL hR
  repeat' split at hL
  all_goals
    subst hL
    simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
    subst hR
  all_goals first
    | exact refuseTwin base _ _
    | exact ⟨base, rfl, rfl⟩
    | exact ⟨releaseRelayTwin base _ _, rfl, rfl⟩

theorem settleTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv) (v : VerifiedTx) :
    TwinT cfg (l.settle cfg env v) (r.settle cfg env v) := by
  have base := twin.withPins
  generalize hL : l.settle cfg env v = A
  generalize hR : r.settle cfg env v = B
  rw [NodeState.eraseEq twin.erase] at hL
  rw [NodeState.etaPins r] at hR
  unfold NodeState.settle at hL hR
  simp only at hL hR
  repeat' split at hL
  all_goals
    subst hL
    simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
    subst hR
  all_goals first | exact refuseTwin base _ _ | exact ⟨base.keep, rfl, rfl⟩

theorem appendAlertTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (event : Alert) :
    Twin cfg (l.appendAlert cfg event) (r.appendAlert cfg event) := by
  have base := twin.withPins
  rw [NodeState.eraseEq twin.erase]
  conv => rhs; rw [NodeState.etaPins r]
  unfold NodeState.appendAlert NodeState.appendAlertWith
  simp only
  repeat' split
  all_goals first | exact base | exact base.keep

theorem recordWatchTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv) (v : VerifiedTx)
    (point : Outpoint) (script : Bytes) :
    TwinT cfg (l.recordWatch cfg env v point script) (r.recordWatch cfg env v point script) := by
  have accepted : l.retainedHistory = r.retainedHistory := twin.field NodeState.retainedHistory (fun _ => rfl)
  have alerts : l.alerts = r.alerts := twin.field NodeState.alerts (fun _ => rfl)
  unfold NodeState.recordWatch
  rw [accepted, alerts]
  simp only
  repeat' split
  all_goals first
    | exact refuseTwin twin _ _
    | exact ⟨twin, rfl, rfl⟩
    | exact ⟨appendAlertTwin twin _, rfl, rfl⟩

theorem recordStaleTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (peer water : Nat) (skew : Int) :
    Twin cfg (l.recordStale cfg peer water skew) (r.recordStale cfg peer water skew) := by
  have diag : l.peerDiagState = r.peerDiagState := twin.field NodeState.peerDiagState (fun _ => rfl)
  have alerts : l.alerts = r.alerts := twin.field NodeState.alerts (fun _ => rfl)
  unfold NodeState.recordStale NodeState.recordStaleWith
  simp only [diag, alerts]
  repeat' split
  all_goals first
    | exact appendAlertTwin (twin.keep (by rw [NodeState.eraseEq twin.erase]; rfl)) _
    | exact twin.keep (by rw [NodeState.eraseEq twin.erase]; rfl)

theorem checkChannelTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv) (h : ChannelHeader) :
    (∃ tl tr, l.checkChannel cfg env h = .error tl ∧ r.checkChannel cfg env h = .error tr ∧ TwinT cfg tl tr) ∨
      ∃ nl nr, l.checkChannel cfg env h = .ok nl ∧ r.checkChannel cfg env h = .ok nr ∧ Twin cfg nl nr := by
  have base := twin.withPins
  generalize hL : l.checkChannel cfg env h = A
  generalize hR : r.checkChannel cfg env h = B
  rw [NodeState.eraseEq twin.erase] at hL
  rw [NodeState.etaPins r] at hR
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at hL hR
  dsimp only at hL hR
  repeat' split at hL
  all_goals
    subst hL
    simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
    subst hR
  all_goals first
    | exact .inl ⟨_, _, rfl, rfl, refuseTwin base _ _⟩
    | exact .inl ⟨_, _, rfl, rfl, refuseTwin base.keep _ _⟩
    | exact .inl ⟨_, _, rfl, rfl, ⟨recordStaleTwin base.keep _ _ _, rfl, rfl⟩⟩
    | exact .inl ⟨_, _, rfl, rfl, ⟨base.keep, rfl, rfl⟩⟩
    | exact .inr ⟨_, _, rfl, rfl, base.keep⟩

theorem storePartialTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (belowL : Below l env.nowEff) (belowR : Below r env.nowEff) (peer : NodeId) (msg : PartialMessage) :
    TwinT cfg (l.storePartial cfg env peer msg) (r.storePartial cfg env peer msg) := by
  have base := twin.withPins
  rw [NodeState.eraseEq twin.erase] at belowL
  have keep := delayedKeepTwin base env.nowEff belowL belowR
  generalize hL : l.storePartial cfg env peer msg = A
  generalize hR : r.storePartial cfg env peer msg = B
  rw [NodeState.eraseEq twin.erase] at hL
  unfold NodeState.storePartial at hL hR
  simp only [Id.run, idPure, Candidate.find] at hL hR
  simp only [keep] at hL
  repeat' split at hL
  all_goals
    subst hL
    simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
    subst hR
  all_goals first
    | exact refuseTwin base _ _
    | exact ⟨base, rfl, rfl⟩
    | exact refuseTwin (base.keep (by rw [NodeState.eraseEq twin.erase]; rfl)) _ _
    | exact ⟨updateCandidateTwin base _ _, rfl, rfl⟩

end S25
