prelude
import S25Proofs.ThresholdLaw
import S25Proofs.Deadline

namespace S25

/-- A holder decision arms exactly when the node was armed or a matching intent carries the
Duress PIN, whether or not the request was accepted. It opens a pair only for an accepted
request: a refused one leaves every candidate as it was. -/
theorem holderDecisionArmsOnDuress (cfg : Config) (s : NodeState) (now : Nat) (i : HolderIntent) :
    (s.holderDecision cfg now i).armed =
        (s.armed || (s.matchingIntents i).any HolderIntent.localDuress) ∧
      (i.localAccepted = false → (s.holderDecision cfg now i).candidates = s.candidates) := by
  refine ⟨rfl, fun refused => ?_⟩
  simp only [NodeState.holderDecision, NodeState.putIntent, NodeState.refreshWindows]
  split
  · simp [refused]
  · rfl

/-- A refused request under the Duress PIN arms the node and opens nothing. -/
theorem refusedDuressDecisionArms (cfg : Config) (s : NodeState) (now : Nat) (i : HolderIntent)
    (duress : i.localDuress = true) (refused : i.localAccepted = false) :
    (s.holderDecision cfg now i).armed = true ∧
      (s.holderDecision cfg now i).candidates = s.candidates := by
  obtain ⟨armed, closed⟩ := holderDecisionArmsOnDuress cfg s now i
  refine ⟨?_, closed refused⟩
  rw [armed, Bool.or_eq_true]
  exact .inr (List.any_eq_true.mpr ⟨i, matchingHead s i, duress⟩)

theorem retirementKeepsLockdown (s : NodeState) (view : ChainView) :
    (s.retirementPass view).lockedDown = s.lockedDown := by
  simp only [NodeState.retirementPass]
  split <;> rfl

/-- After Lockdown a step authorizes nothing but an Escape: every partial authority and every
handoff it emits carries a member of class `escape`. This holds from any state, reachable or
not. -/
theorem lockdownOnlyEscape (cfg : Config) (entry : Attempt) (locked : entry.before.lockedDown = true) :
    ∀ e ∈ (entry.result cfg).effects, ∀ c ∈ e.authorizedMember, c.txClass = .escape := by
  intro e emitted tx authority
  obtain ⟨c, _, eq, ready, _, _⟩ :=
    stepAuthorityHasOrigin cfg entry.before entry.env entry.action e tx emitted authority
  have lockedNow :
      (entry.before.retirementPass (entry.env.effective entry.before).preflight).lockedDown = true :=
    (retirementKeepsLockdown _ _).trans locked
  rw [← eq]
  cases role : c.role
  · simp [Candidate.eligible, role, lockedNow] at ready
  · exact role
  · simp [Candidate.eligible, role, lockedNow] at ready

/-- With `law4`: every handoff a locked-down reachable node emits is an Escape that pays the
sealed escape descriptor, covers the protected value at fire time and carries a full quorum. -/
theorem lockdownEscapePaysSealed (cfg : Config) (entry : Attempt) (reach : Reachable cfg entry.before)
    (locked : entry.before.lockedDown = true) :
    ∀ e ∈ (entry.result cfg).effects, ∀ kind tx outcome, e = .handoff kind tx outcome →
      tx.member.txClass = .escape ∧ cfg.policy.classify tx.member.tx = some .escape ∧
        (entry.before.retirementPass entry.env.preflight).escapeCoverageOk cfg tx.member
          entry.env.preflight = true ∧
        tx.quorumOk cfg = true := by
  intro e emitted kind tx outcome eq
  subst eq
  have escape := lockdownOnlyEscape cfg entry locked _ emitted tx.member rfl
  obtain ⟨_, classified, coverage, quorum, _⟩ :=
    law4 cfg entry reach _ emitted tx (by simp [Effect.escapeHandoff, escape])
  exact ⟨escape, classified, coverage, quorum⟩

/-- The node is armed, holds an opened candidate with the generation and checked member of `c`,
and the selected slot of `c` carries the duress mark. -/
def EscapeHeld (s : NodeState) (c : Candidate) : Prop :=
  s.armed = true ∧
    (∃ c' ∈ s.candidates, c'.gen = c.gen ∧ c'.checked = c.checked ∧ c'.opened = true) ∧
    (s.selectedSlots.find? (fun slot => slot.escapeId == c.id)).any SelectedSlot.duress = true

/-- The fields the Escape window reads are unchanged. -/
def Still (s t : NodeState) : Prop :=
  t.candidates = s.candidates ∧ t.armed = s.armed ∧ t.selectedSlots = s.selectedSlots ∧
    t.overlayDeadline = s.overlayDeadline ∧ t.coordHighWater = s.coordHighWater

theorem Still.refl (s : NodeState) : Still s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem EscapeHeld.still {s t : NodeState} {c : Candidate} (guard : EscapeHeld s c) (still : Still s t) :
    EscapeHeld t c := by
  obtain ⟨cands, armed, slots, _, _⟩ := still
  unfold EscapeHeld
  rw [cands, armed, slots]
  exact guard

theorem EscapeHeld.grow {s t : NodeState} {c : Candidate} (guard : EscapeHeld s c)
    (armed : t.armed = s.armed) (slots : t.selectedSlots = s.selectedSlots)
    (cands : ∀ old ∈ s.candidates, old ∈ t.candidates) : EscapeHeld t c := by
  obtain ⟨wasArmed, ⟨c', mem, same⟩, marked⟩ := guard
  exact ⟨armed.trans wasArmed, ⟨c', cands c' mem, same⟩, slots ▸ marked⟩

theorem slotMapKeeps (slots : List SelectedSlot) (f : SelectedSlot → SelectedSlot) (id : Digest)
    (key : ∀ slot, (f slot).escapeId = slot.escapeId)
    (mark : ∀ slot, slot.duress = true → (f slot).duress = true)
    (held : (slots.find? (fun slot => slot.escapeId == id)).any SelectedSlot.duress = true) :
    ((slots.map f).find? (fun slot => slot.escapeId == id)).any SelectedSlot.duress = true := by
  induction slots with
  | nil => simp at held
  | cons slot rest ih =>
    simp only [List.map_cons, List.find?_cons, key] at held ⊢
    split
    · rename_i hit
      rw [hit] at held
      exact mark slot held
    · rename_i miss
      rw [miss] at held
      exact ih held

theorem releaseTokenStill (s : NodeState) (token : SpendToken) : Still s (s.releaseToken token) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem putIntentStill (s : NodeState) (i : HolderIntent) : Still s (s.putIntent i) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem acquireStill (cfg : Config) (s : NodeState) (token : SpendToken) :
    Still s (s.acquire cfg token).state := by
  unfold NodeState.acquire
  simp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem publishSpendStill (cfg : Config) (s : NodeState) (req : SpendRequest) (i : HolderIntent)
    (reply : Reply) (stage propagate : Bool) :
    Still s (s.publishSpend cfg req i reply stage propagate).state := by
  unfold NodeState.publishSpend
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem evaluatedStill (s : NodeState) (key : ReplayKey) : Still s (s.evaluated key) := by
  unfold NodeState.evaluated
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem publishSpendGuard {cfg : Config} {s : NodeState} {req : SpendRequest} {i : HolderIntent}
    {reply : Reply} {stage propagate : Bool} {c : Candidate} (guard : EscapeHeld s c) :
    EscapeHeld (s.publishSpend cfg req i reply stage propagate).state c :=
  guard.still (publishSpendStill cfg s req i reply stage propagate)

theorem evaluatedGuard {s : NodeState} {key : ReplayKey} {c : Candidate} (guard : EscapeHeld s c) :
    EscapeHeld (s.evaluated key) c :=
  guard.still (evaluatedStill s key)

theorem addReplayGuard {s : NodeState} {key : ReplayKey} {pair : Option (Digest × Digest)}
    {reply : Reply} {c : Candidate} (guard : EscapeHeld s c) : EscapeHeld (s.addReplay key pair reply) c :=
  guard.still ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem retainMembersGuard {s : NodeState} {members : List CheckedTx} {c : Candidate}
    (guard : EscapeHeld s c) : EscapeHeld (s.retainMembers members) c :=
  guard.still ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem reserveSlotGuard {s : NodeState} {hot escape : Digest} {c : Candidate} (guard : EscapeHeld s c) :
    EscapeHeld (s.reserveSlot hot escape) c := by
  unfold NodeState.reserveSlot
  split
  · exact guard
  · rename_i absent
    obtain ⟨armed, cands, marked⟩ := guard
    refine ⟨armed, cands, ?_⟩
    show ((⟨escape, hot, false, 0⟩ :: s.selectedSlots).find? _).any _ = true
    rw [List.find?_cons]
    split
    · rename_i hit
      cases found : s.selectedSlots.find? (fun slot => slot.escapeId == c.id) with
      | none => simp [found] at marked
      | some slot =>
        have key := List.find?_some found
        have mem := List.mem_of_find?_eq_some found
        refine False.elim (absent (List.any_eq_true.mpr ⟨slot, mem, ?_⟩))
        simp only [beq_iff_eq] at hit key ⊢
        exact key.trans hit.symm
    · exact marked

theorem acceptanceScheduleGuard {cfg : Config} {s : NodeState} {now : Nat} {hot : Option Candidate}
    {c : Candidate} (guard : EscapeHeld s c) : EscapeHeld (s.acceptanceSchedule cfg now hot) c := by
  obtain ⟨armed, cands, marked⟩ := guard
  exact ⟨armed, cands, slotMapKeeps _ _ _ (fun _ => rfl) (fun _ h => h) marked⟩

theorem holderDecisionGuard {cfg : Config} {s : NodeState} {now : Nat} {i : HolderIntent}
    {c : Candidate} (guard : EscapeHeld s c) : EscapeHeld (s.holderDecision cfg now i) c := by
  obtain ⟨armed, ⟨c', mem, gen, checked, opened⟩, marked⟩ := guard
  refine ⟨?_, ?_, ?_⟩
  · simp [NodeState.holderDecision, NodeState.putIntent, NodeState.refreshWindows, armed]
  · simp only [NodeState.holderDecision, NodeState.putIntent, NodeState.refreshWindows]
    split
    · split
      · refine ⟨_, List.mem_map.mpr ⟨c', mem, rfl⟩, ?_⟩
        split
        · exact ⟨gen, checked, rfl⟩
        · exact ⟨gen, checked, opened⟩
      · exact ⟨c', mem, gen, checked, opened⟩
    · exact ⟨c', mem, gen, checked, opened⟩
  · simp only [NodeState.holderDecision, NodeState.putIntent, NodeState.refreshWindows]
    refine slotMapKeeps _ _ _ (fun _ => rfl) (fun _ h => h) (slotMapKeeps _ _ _ ?_ ?_ marked)
    · intro slot
      split <;> rfl
    · intro slot h
      split
      · simp [h]
      · exact h

theorem appendAlertWithStill (s : NodeState) (capacity : Nat) (event : Alert) :
    Still s (s.appendAlertWith capacity event) := by
  unfold NodeState.appendAlertWith
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem recordStaleWithStill (s : NodeState) (capacity peer water : Nat) (skew : Int) :
    Still s (s.recordStaleWith capacity peer water skew) := by
  unfold NodeState.recordStaleWith
  simp only
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact appendAlertWithStill _ _ _

theorem checkChannelStill (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (next : NodeState) (ok : s.checkChannel cfg env h = .ok next) : Still s next := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at ok
  dsimp only at ok
  repeat' (split at ok <;> try contradiction)
  all_goals (cases ok; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem checkChannelErrorStill (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (t : Transition Empty) (failed : s.checkChannel cfg env h = .error t) : Still s t.state := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at failed
  dsimp only at failed
  repeat' (split at failed <;> try contradiction)
  all_goals first
    | (cases failed; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    | (cases failed; exact recordStaleWithStill _ _ _ _ _)

theorem startAlternateStill (cfg : Config) (s : NodeState) (receipt : CarrierReceipt)
    (key : CarrierKey) (owner : SpendToken) (req : SpendRequest) (outer : Bool) :
    Still s (s.startAlternate cfg receipt key owner req outer).state := by
  unfold NodeState.startAlternate
  simp only [Id.run, idPure, idBind]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem retainFailedRelayStill (s : NodeState) (env : StepEnv) (effects : List Effect) :
    Still s (s.retainFailedRelay env effects) := by
  unfold NodeState.retainFailedRelay
  simp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem countHolderGuard {cfg : Config} {s : NodeState} {env : StepEnv} {peer : NodeId}
    {key : CarrierKey} {t : NodeState} {c : Candidate}
    (counted : s.countHolder cfg env peer key = some t) (guard : EscapeHeld s c) : EscapeHeld t c := by
  simp only [NodeState.countHolder, bind, Option.bind] at counted
  split at counted
  · contradiction
  · simp only at counted
    repeat' split at counted
    all_goals first
      | contradiction
      | (simp only [Option.some.injEq] at counted
         subst counted
         first
           | exact holderDecisionGuard guard
           | exact guard.still (putIntentStill _ _))

theorem confirmCarrierGuard {cfg : Config} {s : NodeState} {env : StepEnv} {receipt : CarrierReceipt}
    {key : CarrierKey} {c : Candidate} (guard : EscapeHeld s c) :
    EscapeHeld (s.confirmCarrier cfg env receipt key).state c := by
  unfold NodeState.confirmCarrier
  dsimp only
  split
  · exact guard
  · split
    · exact guard
    · exact countHolderGuard ‹_› guard

theorem finishCarrierReceiptGuard {cfg : Config} {s : NodeState} {env : StepEnv}
    {receipt : CarrierReceipt} {stale : Bool} {v : CarrierLookup} {c : Candidate}
    (guard : EscapeHeld s c) : EscapeHeld (s.finishCarrierReceipt cfg env receipt stale v).state c := by
  cases v <;> simp only [NodeState.finishCarrierReceipt]
  all_goals first | exact guard | skip
  split
  · exact guard
  · exact confirmCarrierGuard guard

theorem resolveCarrierGuard {cfg : Config} {s : NodeState} {env : StepEnv} {peer : NodeId}
    {req : SpendRequest} {token : SpendToken} {stale : Bool} {c : Candidate} (guard : EscapeHeld s c) :
    EscapeHeld (s.resolveCarrier cfg env peer req token stale).state c := by
  unfold NodeState.resolveCarrier
  dsimp only
  split
  · exact guard.still (startAlternateStill cfg s _ _ _ _ _)
  · exact finishCarrierReceiptGuard guard

theorem staleRelayGuard {cfg : Config} {s : NodeState} {env : StepEnv} {header : ChannelHeader}
    {req : Request} {token : SpendToken} {c : Candidate} (guard : EscapeHeld s c) :
    EscapeHeld (s.staleRelay cfg env header req token).state c := by
  cases req <;> simp only [NodeState.staleRelay]
  · split
    · exact resolveCarrierGuard guard
    · exact guard
  · exact guard

theorem registerSpendGuard {cfg : Config} {s : NodeState} {env : StepEnv} {req : SpendRequest}
    {i : HolderIntent} {hot escape : CheckedTx} {charges : List Reservation} {c : Candidate}
    (guard : EscapeHeld s c) : EscapeHeld (s.registerSpend cfg env req i hot escape charges).state c := by
  unfold NodeState.registerSpend
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, idBind]
  all_goals first
    | exact publishSpendGuard guard
    | exact publishSpendGuard (reserveSlotGuard guard)
    | exact publishSpendGuard (acceptanceScheduleGuard (addReplayGuard guard))
    | exact publishSpendGuard (acceptanceScheduleGuard (addReplayGuard (reserveSlotGuard
        (retainMembersGuard (guard.grow rfl rfl
          (fun _ mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))))))

theorem registerRefreshGuard {cfg : Config} {s : NodeState} {reg : StepEnv} {req : RefreshRequest}
    {c : Candidate} (guard : EscapeHeld s c) : EscapeHeld (s.registerRefresh cfg reg req).state c := by
  unfold NodeState.registerRefresh
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, idBind, refuseState, relayState]
  all_goals first
    | exact guard
    | exact evaluatedGuard guard
    | exact addReplayGuard (retainMembersGuard (guard.grow rfl rfl
        (fun _ mem => List.mem_cons_of_mem _ mem)))
    | exact addReplayGuard (retainMembersGuard ((evaluatedGuard guard).grow rfl rfl
        (fun _ mem => List.mem_cons_of_mem _ mem)))

theorem escapeSlot (s : NodeState) (c : Candidate) (escape : c.role = .escape) :
    s.selectedSlot c = s.selectedSlots.find? (fun slot => slot.escapeId == c.id) := by
  simp only [NodeState.selectedSlot, escape]

/-- What keeps a prune or an eviction from dropping the Escape `c` while no clock sample passes
`bound`: the node is `EscapeHeld`, the deadline before the step leaves the window open through
`bound`, and so does the window close recorded on the selected slot. -/
structure Shield (cfg : Config) (s : NodeState) (c : Candidate) (bound : Nat) : Prop where
  guard : EscapeHeld s c
  escape : c.role = .escape
  deadline : bound ≤ s.overlayDeadline + cfg.policy.slack
  slot : (s.selectedSlots.find? (fun slot => slot.escapeId == c.id)).any
    (fun slot => decide (bound ≤ slot.windowClose)) = true

/-- Every clock sample one step can take is at most `bound`. -/
structure Timely (s : NodeState) (env : StepEnv) (bound : Nat) : Prop where
  water : s.coordHighWater ≤ bound
  now : env.nowEff ≤ bound
  wall : env.rawWall ≤ bound
  registration : ∀ clocks, env.registration = some clocks → clocks.rawWall ≤ bound

theorem Shield.still {cfg : Config} {s t : NodeState} {c : Candidate} {bound : Nat}
    (shield : Shield cfg s c bound) (still : Still s t) : Shield cfg t c bound := by
  refine ⟨shield.guard.still still, shield.escape, ?_, ?_⟩
  · rw [still.2.2.2.1]
    exact shield.deadline
  · rw [still.2.2.1]
    exact shield.slot

theorem Timely.still {s t : NodeState} {env : StepEnv} {bound : Nat}
    (timely : Timely s env bound) (still : Still s t) : Timely t env bound :=
  ⟨still.2.2.2.2 ▸ timely.water, timely.now, timely.wall, timely.registration⟩

theorem registrationBound (s : NodeState) (env : StepEnv) (bound : Nat)
    (water : s.coordHighWater ≤ bound) (wall : env.rawWall ≤ bound)
    (registration : ∀ clocks, env.registration = some clocks → clocks.rawWall ≤ bound) :
    (env.registrationSample s).nowEff ≤ bound := by
  unfold StepEnv.registrationSample
  split
  · exact Nat.max_le.mpr ⟨water, wall⟩
  · rename_i clocks eq
    exact Nat.max_le.mpr ⟨water, registration clocks eq⟩

theorem Shield.keeps {cfg : Config} {s : NodeState} {c : Candidate} {bound : Nat}
    (shield : Shield cfg s c bound) (c' : Candidate) (checked : c'.checked = c.checked)
    (now : Nat) (early : now ≤ bound) :
    s.delayedKeep c' now = true ∧ ¬ now > s.overlayDeadline + cfg.policy.slack := by
  have role : c'.role = .escape := by
    simpa [Candidate.role, checked] using shield.escape
  have id : c'.id = c.id := by simp [Candidate.id, checked]
  refine ⟨?_, Nat.not_lt.mpr (Nat.le_trans early shield.deadline)⟩
  have slot := shield.slot
  rw [NodeState.delayedKeep, escapeSlot s c' role, id]
  cases found : s.selectedSlots.find? (fun slot => slot.escapeId == c.id) with
  | none => simp [found] at slot
  | some entry =>
    simp only [found, Option.any_some, decide_eq_true_eq] at slot ⊢
    exact Nat.le_trans early slot

theorem pruneGuard {cfg : Config} {s : NodeState} {env : StepEnv} {c : Candidate} {bound : Nat}
    (shield : Shield cfg s c bound) (now : env.nowEff ≤ bound) : EscapeHeld (s.prune cfg env) c := by
  obtain ⟨armed, ⟨c', mem, gen, checked, opened⟩, marked⟩ := shield.guard
  obtain ⟨kept, inside⟩ := shield.keeps c' checked env.nowEff now
  refine ⟨armed, ⟨c', ?_, gen, checked, opened⟩, marked⟩
  simp only [NodeState.prune, NodeState.refund, List.mem_filter]
  refine ⟨mem, ?_⟩
  simp [kept, inside]

theorem evictGuard {cfg : Config} {s : NodeState} {env : StepEnv} {c found : Candidate} {bound : Nat}
    {id : Digest} (shield : Shield cfg s c bound) (resident : Candidate.find s c.id = some c)
    (now : env.nowEff ≤ bound) (lookup : Candidate.find s id = some found)
    (expired : (decide (found.checked.expiry < env.nowEff) && !s.delayedKeep found env.nowEff) = true) :
    EscapeHeld (s.evict found.id env.rawWall) c := by
  obtain ⟨armed, ⟨c', mem, gen, checked, opened⟩, marked⟩ := shield.guard
  refine ⟨armed, ⟨c', ?_, gen, checked, opened⟩, marked⟩
  simp only [NodeState.evict, NodeState.refund, List.mem_filter]
  refine ⟨mem, ?_⟩
  have same : c'.id = c.id := by simp [Candidate.id, checked]
  rw [same]
  cases hit : c.id == found.id
  · simp [bne, hit]
  · have key : found.id = id := by
      simpa [Candidate.find] using List.find?_some lookup
    have idEq : c.id = id := (beq_iff_eq.mp hit).trans key
    rw [← idEq, resident] at lookup
    cases lookup
    have kept := (shield.keeps c rfl env.nowEff now).1
    simp [kept] at expired

theorem updateCandidateGuard {s : NodeState} {id : Digest} {f : Candidate → Candidate} {c : Candidate}
    (guard : EscapeHeld s c)
    (keeps : ∀ old, (f old).gen = old.gen ∧ (f old).checked = old.checked ∧ (f old).opened = old.opened) :
    EscapeHeld (s.updateCandidate id f) c := by
  obtain ⟨armed, ⟨c', mem, gen, checked, opened⟩, marked⟩ := guard
  refine ⟨armed, ⟨_, List.mem_map.mpr ⟨c', mem, rfl⟩, ?_⟩, marked⟩
  split
  · obtain ⟨g, k, o⟩ := keeps c'
    exact ⟨g.trans gen, k.trans checked, o.trans opened⟩
  · exact ⟨gen, checked, opened⟩

theorem storePartialGuard {cfg : Config} {s : NodeState} {env : StepEnv} {peer : NodeId}
    {msg : PartialMessage} {c : Candidate} {bound : Nat} (shield : Shield cfg s c bound)
    (resident : Candidate.find s c.id = some c) (now : env.nowEff ≤ bound) :
    EscapeHeld (s.storePartial cfg env peer msg).state c := by
  unfold NodeState.storePartial
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, idBind, refuseState]
  all_goals first
    | exact shield.guard
    | exact evictGuard shield resident now (by assumption) (by assumption)
    | exact updateCandidateGuard shield.guard (fun _ => by split <;> exact ⟨rfl, rfl, rfl⟩)

theorem foldMaxBound (rows : List NonceRecord) (start bound : Nat) (low : start ≤ bound)
    (each : ∀ n ∈ rows, n.expiry ≤ bound) :
    rows.foldl (fun w n => max w n.expiry) start ≤ bound := by
  induction rows generalizing start with
  | nil => exact low
  | cons n rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (Nat.max_le.mpr ⟨low, each n (List.mem_cons_self ..)⟩)
      (fun m mem => each m (List.mem_cons_of_mem _ mem))

/-- Admitting a nonce leaves the window fields alone and raises the coordinator high water no
further than the effective time: a reclaimed record is no longer live. -/
theorem admitNonceWindow (cfg : Config) (s : NodeState) (env : StepEnv) (r : Request)
    (admitted : NodeState) (n : NonceRecord) (ok : s.admitNonce cfg env r = .ok (admitted, n)) :
    admitted.candidates = s.candidates ∧ admitted.armed = s.armed ∧
      admitted.selectedSlots = s.selectedSlots ∧ admitted.overlayDeadline = s.overlayDeadline ∧
      admitted.coordHighWater ≤ max s.coordHighWater env.nowEff := by
  unfold NodeState.admitNonce at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' (split at ok <;> try contradiction)
  all_goals
    cases ok
    refine ⟨rfl, rfl, rfl, rfl, foldMaxBound _ _ _ (Nat.le_max_left ..) ?_⟩
    intro m mem
    simp only [List.mem_filter, NonceRecord.live, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at mem
    omega

theorem Shield.admission {cfg : Config} {s admitted : NodeState} {env : StepEnv} {r : Request}
    {n : NonceRecord} {c : Candidate} {bound : Nat} (shield : Shield cfg s c bound)
    (timely : Timely s env bound) (ok : s.admitNonce cfg env r = .ok (admitted, n)) :
    Shield cfg admitted c bound ∧ Timely admitted env bound := by
  obtain ⟨cands, armed, slots, deadline, water⟩ := admitNonceWindow cfg s env r admitted n ok
  refine ⟨⟨?_, shield.escape, deadline ▸ shield.deadline, slots ▸ shield.slot⟩,
    ⟨Nat.le_trans water (Nat.max_le.mpr ⟨timely.water, timely.now⟩), timely.now, timely.wall,
      timely.registration⟩⟩
  unfold EscapeHeld
  rw [cands, armed, slots]
  exact shield.guard

theorem freshSpendGuard {cfg : Config} {s : NodeState} {env : StepEnv} {req : SpendRequest}
    {i : HolderIntent} {c : Candidate} {bound : Nat} (shield : Shield cfg s c bound)
    (now : env.nowEff ≤ bound) : EscapeHeld (s.freshSpend cfg env req i).state c := by
  have guard := shield.guard
  have pruned := pruneGuard shield now
  unfold NodeState.freshSpend
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, idBind]
  all_goals first
    | exact publishSpendGuard guard
    | exact publishSpendGuard pruned
    | exact publishSpendGuard (evaluatedGuard pruned)
    | exact publishSpendGuard (reserveSlotGuard pruned)
    | exact publishSpendGuard (reserveSlotGuard (evaluatedGuard pruned))
    | exact publishSpendGuard (addReplayGuard pruned)
    | exact publishSpendGuard (addReplayGuard (evaluatedGuard pruned))
    | exact registerSpendGuard pruned
    | exact registerSpendGuard (evaluatedGuard pruned)

theorem ruleSpendGuard {cfg : Config} {s : NodeState} {env : StepEnv} {req : SpendRequest}
    {i : HolderIntent} {pin : PinVerdict} {c : Candidate} {bound : Nat} (shield : Shield cfg s c bound)
    (now : (env.registrationSample s).nowEff ≤ bound) :
    EscapeHeld (s.ruleSpend cfg env req i pin).state c := by
  have guard := shield.guard
  unfold NodeState.ruleSpend
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, idBind]
  all_goals first
    | exact publishSpendGuard guard
    | exact publishSpendGuard (acceptanceScheduleGuard guard)
    | exact freshSpendGuard shield now

theorem spendOwnerGuard {cfg : Config} {s : NodeState} {env : StepEnv} {req : SpendRequest}
    {c : Candidate} {bound : Nat} (shield : Shield cfg s c bound) (timely : Timely s env bound) :
    EscapeHeld (s.spendOwner cfg env req).state c := by
  unfold NodeState.spendOwner NodeState.spendOwnerWith
  split
  · exact shield.guard
  · rename_i admitted nonce ok
    obtain ⟨inner, times⟩ := shield.admission timely ok
    simp only [Id.run]
    repeat' split
    all_goals simp only [idPure, idBind, refuseState, relayState]
    all_goals first
      | exact inner.guard
      | exact ruleSpendGuard inner
          (registrationBound _ _ _ times.water times.wall times.registration)

theorem ingressSpendGuard {cfg : Config} {s : NodeState} {env : StepEnv} {token : SpendToken}
    {req : SpendRequest} {c : Candidate} {bound : Nat} (shield : Shield cfg s c bound)
    (timely : Timely s env bound) : EscapeHeld (s.ingressSpend cfg env token req).state c := by
  unfold NodeState.ingressSpend
  split
  · exact shield.guard
  · exact (spendOwnerGuard shield timely).still (releaseTokenStill _ _)

theorem ingressRefreshGuard {cfg : Config} {s : NodeState} {env : StepEnv} {req : RefreshRequest}
    {c : Candidate} {bound : Nat} (shield : Shield cfg s c bound) (timely : Timely s env bound) :
    EscapeHeld (s.ingressRefresh cfg env req).state c := by
  unfold NodeState.ingressRefresh
  split
  · exact shield.guard
  · rename_i admitted nonce ok
    obtain ⟨inner, times⟩ := shield.admission timely ok
    simp only [Id.run]
    repeat' split
    all_goals simp only [idPure, idBind, refuseState, relayState]
    all_goals first
      | exact inner.guard
      | exact registerRefreshGuard (pruneGuard inner
          (registrationBound _ _ _ times.water times.wall times.registration))

theorem receiveRelayGuard {cfg : Config} {s : NodeState} {env : StepEnv} {peer : NodeId}
    {req : Request} {token : SpendToken} {c : Candidate} {bound : Nat}
    (shield : Shield cfg s c bound) (timely : Timely s env bound) :
    EscapeHeld (s.receiveRelay cfg env peer req token).state c := by
  cases req with
  | refresh r => exact ingressRefreshGuard shield timely
  | spend r =>
    have guard := shield.guard
    have held := acquireStill cfg s token
    unfold NodeState.receiveRelay NodeState.relaySpend
    simp only [Id.run]
    repeat' split
    all_goals simp only [idPure, idBind, Transition.withoutEffects]
    all_goals first
      | exact guard
      | exact guard.still (releaseTokenStill _ _)
      | exact resolveCarrierGuard (guard.still (releaseTokenStill _ _))
      | exact guard.still held
      | exact resolveCarrierGuard (ingressSpendGuard shield timely)
      | exact resolveCarrierGuard (ingressSpendGuard (shield.still held) (timely.still held))

theorem findStill {s t : NodeState} (still : Still s t) (id : Digest) :
    Candidate.find t id = Candidate.find s id := by
  unfold Candidate.find
  rw [still.1]

theorem runGuard {cfg : Config} {s : NodeState} {env : StepEnv} {action : Action} {c : Candidate}
    {bound : Nat} (peer : action.channel = true) (shield : Shield cfg s c bound)
    (resident : Candidate.find s c.id = some c) (timely : Timely s env bound) :
    EscapeHeld (Node.run cfg s env action).state c := by
  cases action <;> simp only [Action.channel] at peer
  all_goals first | contradiction | skip
  case receiveRelay header req token =>
    simp only [Node.run, Node.runRelay]
    split
    · rename_i next ok
      have still := checkChannelStill cfg s env header next ok
      exact receiveRelayGuard (shield.still still) (timely.still still)
    · rename_i denied failed
      have still := checkChannelErrorStill cfg s env header denied failed
      split
      · exact staleRelayGuard (shield.guard.still still)
      · exact shield.guard.still still
  case receivePartial header msg =>
    simp only [Node.run]
    split
    · rename_i next ok
      have still := checkChannelStill cfg s env header next ok
      exact storePartialGuard (shield.still still) ((findStill still c.id).trans resident) timely.now
    · exact shield.guard.still (checkChannelErrorStill cfg s env header _ ‹_›)

theorem finishGuard (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (effects : List Effect) (t : Transition Effect) (c : Candidate) (guard : EscapeHeld s c)
    (step : EscapeHeld t.state c) :
    let final := Node.commitLatches s ((Node.commitLedger cfg s t).state.retainFailedRelay env effects) env action
    EscapeHeld final c := by
  intro final
  have ledger : EscapeHeld (Node.commitLedger cfg s t).state c := by
    unfold Node.commitLedger
    split
    · exact step
    · exact guard
  obtain ⟨armed, cands, marked⟩ := ledger.still (retainFailedRelayStill _ env effects)
  refine ⟨?_, cands, marked⟩
  show (s.armed || _) = true
  rw [armed, Bool.or_true]

/-- A peer cannot close the Escape window. Take an armed node on which the Escape `c` is the
resident candidate for its id, opened, with a duress-marked selected slot, and let `bound` be at
or above every clock sample one step can take: the coordinator high water, the wall clock and
the registration sample. If `bound` is inside the window of the deadline held before the step and
inside the window close recorded on the slot, then whatever a `receiveRelay` or `receivePartial`
carries, after the step the node is still armed and still holds that candidate, opened, with a
duress-marked slot.

The window is measured against the deadline before the step. A message that arrives after the
window has closed prunes the Escape first and can then slide a due deadline to the present, so
the deadline after the step says nothing about whether the Escape was still inside its window. -/
theorem peerCannotCloseEscapeWindow (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (c : Candidate) (slot : SelectedSlot) (bound : Nat)
    (peer : action.channel = true)
    (armed : s.armed = true)
    (resident : Candidate.find s c.id = some c) (escape : c.role = .escape) (opened : c.opened = true)
    (selected : s.selectedSlot c = some slot) (duress : slot.duress = true)
    (water : s.coordHighWater ≤ bound) (wall : env.rawWall ≤ bound)
    (registration : ∀ clocks, env.registration = some clocks → clocks.rawWall ≤ bound)
    (window : bound ≤ s.overlayDeadline + cfg.policy.slack) (slotOpen : bound ≤ slot.windowClose) :
    let t := (Node.step cfg s env action).state
    t.armed = true ∧ ∃ c' ∈ t.candidates, c'.gen = c.gen ∧ c'.checked = c.checked ∧ c'.opened = true ∧
      ∃ slot', t.selectedSlot c' = some slot' ∧ slot'.duress = true := by
  intro t
  rw [escapeSlot s c escape] at selected
  have guard : EscapeHeld s c :=
    ⟨armed, ⟨c, List.mem_of_find?_eq_some resident, rfl, rfl, opened⟩, by simp [selected, duress]⟩
  have shield : Shield cfg s c bound := ⟨guard, escape, window, by simp [selected, slotOpen]⟩
  have timely : Timely s (env.effective s) bound :=
    ⟨water, Nat.max_le.mpr ⟨water, wall⟩, wall, registration⟩
  have final : EscapeHeld t c := by
    show EscapeHeld (Node.step cfg s env action).state c
    unfold Node.step Node.stepWith
    simp only
    refine finishGuard cfg s _ action _ _ c guard ?_
    split
    · refine guard.still ?_
      split
      · exact releaseTokenStill _ _
      · exact Still.refl s
    · exact runGuard peer shield resident timely
  obtain ⟨stillArmed, ⟨c', mem, gen, checked, stillOpen⟩, marked⟩ := final
  refine ⟨stillArmed, c', mem, gen, checked, stillOpen, ?_⟩
  have role : c'.role = .escape := by simpa [Candidate.role, checked] using escape
  have id : c'.id = c.id := by simp [Candidate.id, checked]
  rw [escapeSlot t c' role, id]
  cases found : t.selectedSlots.find? (fun slot => slot.escapeId == c.id) with
  | none => simp [found] at marked
  | some slot' => exact ⟨slot', rfl, by simpa [found] using marked⟩

/-- What one federation step changes among the states, the exposed authority, the handoffs and
the extracted keys: nothing, one extracted member key, or one node's `Node.step` collected into
the world. -/
inductive StepShape (cfg : FederationConfig) (world next : Federation) : Prop where
  | idle (states : next.states = world.states)
      (exposed : next.exposedAuthority = world.exposedAuthority)
      (handed : next.handoffs = world.handoffs) (keys : next.extractedKeys = world.extractedKeys)
  | extract (key : Digest) (member : cfg.policy.members.any (fun m => m.signer == key) = true)
      (states : next.states = world.states)
      (exposed : next.exposedAuthority = world.exposedAuthority)
      (handed : next.handoffs = world.handoffs)
      (keys : next.extractedKeys = world.extractedKeys ++ [key])
  | node (config : Config) (node : NodeId) (state : NodeState) (env : StepEnv) (action : Action)
      (chosen : cfg.nodes.find? (fun c => c.member.node == node) = some config)
      (found : world.lookup node = some state)
      (states : next.states = (world.collect node (Node.step config state env action)).states)
      (exposed : next.exposedAuthority =
        (world.collect node (Node.step config state env action)).exposedAuthority)
      (handed : next.handoffs = (world.collect node (Node.step config state env action)).handoffs)
      (keys : next.extractedKeys = world.extractedKeys)

theorem applyNodeShape (cfg : FederationConfig) (world : Federation) (node : NodeId)
    (env : StepEnv) (action : Action) : StepShape cfg world (world.applyNode cfg node env action) := by
  unfold Federation.applyNode
  cases chosen : cfg.nodes.find? (fun c => c.member.node == node) with
  | none => exact .idle rfl rfl rfl rfl
  | some config =>
    cases found : world.lookup node with
    | none => simpa [chosen, found] using (StepShape.idle rfl rfl rfl rfl : StepShape cfg world world)
    | some state =>
      simp only [Id.run]
      exact .node config node state env action chosen found rfl rfl rfl rfl

theorem StepShape.rebase {cfg : FederationConfig} {world base next : Federation}
    (shape : StepShape cfg base next) (states : base.states = world.states)
    (exposed : base.exposedAuthority = world.exposedAuthority)
    (handed : base.handoffs = world.handoffs) (keys : base.extractedKeys = world.extractedKeys) :
    StepShape cfg world next := by
  cases shape with
  | idle a b c d => exact .idle (a.trans states) (b.trans exposed) (c.trans handed) (d.trans keys)
  | extract key member a b c d =>
    exact .extract key member (a.trans states) (b.trans exposed) (c.trans handed) (keys ▸ d)
  | node config node state env action chosen found a b c d =>
    refine .node config node state env action chosen ?_ ?_ ?_ ?_ (d.trans keys)
    · unfold Federation.lookup at found ⊢
      rw [← states]
      exact found
    · show next.states = world.states.map _
      rw [← states]
      exact a
    · show next.exposedAuthority = List.foldl _ world.exposedAuthority _
      rw [← exposed]
      exact b
    · show next.handoffs = world.handoffs ++ _
      rw [← handed]
      exact c

theorem stepShape (cfg : FederationConfig) (world : Federation) (action : FederationAction) :
    StepShape cfg world (world.step cfg action) := by
  cases action with
  | attempt node env action => exact applyNodeShape cfg world node env action
  | deliver index header token env =>
    simp only [Federation.step]
    split
    · exact .idle rfl rfl rfl rfl
    · exact (applyNodeShape cfg _ _ env _).rebase rfl rfl rfl rfl
  | extract key =>
    simp only [Federation.step]
    split
    · exact .idle rfl rfl rfl rfl
    · have member : cfg.policy.members.any (fun m => m.signer == key) = true := by
        cases any : cfg.policy.members.any (fun m => m.signer == key) <;> simp_all
      exact .extract key member rfl rfl rfl rfl

/-- Each node's generations and shares are its own, and every key the federation counts, by
exposed authority or by extraction, is a member's signing key. -/
structure SignerInv (cfg : FederationConfig) (world : Federation) : Prop where
  own : ∀ p ∈ world.states, ∀ config,
    cfg.nodes.find? (fun c => c.member.node == p.1) = some config → GenInv config p.2.sched
  exposed : ∀ a ∈ world.exposedAuthority, a.descriptorSigner ∈ cfg.policy.members.map Member.signer
  extracted : ∀ key ∈ world.extractedKeys, key ∈ cfg.policy.members.map Member.signer

theorem SignerInv.step {cfg : FederationConfig} {world next : Federation} (inv : SignerInv cfg world)
    (shape : StepShape cfg world next) : SignerInv cfg next := by
  cases shape with
  | idle states exposed handed keys =>
    exact ⟨fun p mem => inv.own p (states ▸ mem), fun a mem => inv.exposed a (exposed ▸ mem),
      fun k mem => inv.extracted k (keys ▸ mem)⟩
  | extract key member states exposed handed keys =>
    refine ⟨fun p mem => inv.own p (states ▸ mem), fun a mem => inv.exposed a (exposed ▸ mem), ?_⟩
    intro k mem
    rw [keys] at mem
    rcases List.mem_append.mp mem with old | new
    · exact inv.extracted k old
    · simp only [List.mem_singleton] at new
      subst new
      obtain ⟨m, mMem, eq⟩ := List.any_eq_true.mp member
      exact List.mem_map.mpr ⟨m, mMem, by simpa using eq⟩
  | node config node state env action chosen found states exposed handed keys =>
    have stateMem := lookupMem found
    have own := inv.own _ stateMem config chosen
    refine ⟨?_, ?_, fun k mem => inv.extracted k (keys ▸ mem)⟩
    · intro p mem config' chosen'
      rw [states] at mem
      rcases collectStates world node _ p mem with old | rfl
      · exact inv.own p old config' chosen'
      · have same : config' = config := Option.some.inj (chosen'.symm.trans chosen)
        subst same
        exact (stepTightens config' state env action).inv own
    · intro a mem
      rw [exposed] at mem
      rcases collectExposed world node _ a mem with old | ⟨row, emitted, rfl⟩
      · exact inv.exposed a old
      · obtain ⟨c, cMem, _, _, _, share⟩ :=
          stepAuthorityHasOrigin config state env action _ row.member emitted rfl
        have signer : row.share.signer = config.member.signer := own.2.2 c cMem row.share share
        show row.share.signer ∈ _
        rw [signer, ← cfg.membership]
        exact List.mem_map.mpr ⟨config.member,
          List.mem_map.mpr ⟨config, List.mem_of_find?_eq_some chosen, rfl⟩, rfl⟩

theorem signerInv (cfg : FederationConfig) (trace : List FederationAction) :
    SignerInv cfg (Federation.run cfg trace) := by
  rw [← List.reverse_reverse trace]
  generalize trace.reverse = rev
  induction rev with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro p mem config _
      obtain ⟨c0, _, rfl⟩ := List.mem_map.mp mem
      refine ⟨?_, ?_, ?_⟩ <;> intro c cMem <;> simp [NodeState.sched, Node.initial] at cMem
    · intro a mem
      simp [Federation.run, Federation.initial] at mem
    · intro k mem
      simp [Federation.run, Federation.initial] at mem
  | cons next rest ih =>
    rw [List.reverse_cons, runSnoc]
    exact ih.step (stepShape cfg _ next)

theorem armedNotHot (config : Config) (state : NodeState) (env : StepEnv) (c : Candidate)
    (armed : state.armed = true)
    (eligible : c.eligible config (state.retirementPass env.preflight) env = true) : c.role ≠ .hot := by
  intro hot
  rw [armStopsHot config _ env c hot ((retirementKeepsArm _ _).trans armed)] at eligible
  contradiction

/-- Since `base`: the nodes that sign with a key of `blocking` are armed, none of them has added
authority for `message` at `index`, and none of them has handed `tx` off. -/
structure FreezeInv (cfg : FederationConfig) (blocking : List Digest) (message : Digest) (index : Nat)
    (tx : UnsignedTx) (base world : Federation) : Prop where
  armed : ∀ config ∈ cfg.nodes, config.member.signer ∈ blocking →
    ∀ p ∈ world.states, p.1 = config.member.node → p.2.armed = true
  exposed : ∀ signer ∈ blocking, Authority.mk message index signer ∈ world.exposedAuthority →
    Authority.mk message index signer ∈ base.exposedAuthority
  handed : ∀ sent ∈ world.handoffs, sent.2.member.tx = tx → sent ∈ base.handoffs ∨
    ∀ config, cfg.nodes.find? (fun c => c.member.node == sent.1) = some config →
      config.member.signer ∉ blocking

theorem FreezeInv.step {cfg : FederationConfig} {blocking : List Digest} {tx : UnsignedTx}
    {fact : InputFact} {index : Nat} {sm : SigningMessage} {base world next : Federation}
    (inv : FreezeInv cfg blocking (sm tx fact index) index tx base world)
    (sound : ∀ p ∈ world.states, ∀ c ∈ p.2.candidates, c.Sound cfg.policy sm)
    (signers : SignerInv cfg world)
    (external : (cfg.policy.destinations tx).any (fun o => !cfg.policy.escape o) = true)
    (injective : ∀ target other targetFact otherFact idx,
      sm target targetFact idx = sm other otherFact idx → target = other)
    (shape : StepShape cfg world next) :
    FreezeInv cfg blocking (sm tx fact index) index tx base next := by
  cases shape with
  | idle states exposed handed keys =>
    exact ⟨fun config mem inB p pMem => inv.armed config mem inB p (states ▸ pMem),
      fun signer inB mem => inv.exposed signer inB (exposed ▸ mem),
      fun sent mem => inv.handed sent (handed ▸ mem)⟩
  | extract key member states exposed handed keys =>
    exact ⟨fun config mem inB p pMem => inv.armed config mem inB p (states ▸ pMem),
      fun signer inB mem => inv.exposed signer inB (exposed ▸ mem),
      fun sent mem => inv.handed sent (handed ▸ mem)⟩
  | node config node state env action chosen found states exposed handed keys =>
    have stateMem := lookupMem found
    have inNodes := List.mem_of_find?_eq_some chosen
    have atNode : node = config.member.node := by
      have := List.find?_some chosen
      simp only [beq_iff_eq] at this
      exact this.symm
    refine ⟨?_, ?_, ?_⟩
    · intro config' mem' inB p pMem here
      rw [states] at pMem
      rcases collectStates world node _ p pMem with old | rfl
      · exact inv.armed config' mem' inB p old here
      · exact (nodeLatchesMonotone config state env action).2.2
          (inv.armed config' mem' inB (node, state) stateMem here)
    · intro signer inB mem
      rw [exposed] at mem
      rcases collectExposed world node _ _ mem with old | ⟨row, emitted, eq⟩
      · exact inv.exposed signer inB old
      · exfalso
        obtain ⟨c, cMem, _, eligible, _, share⟩ :=
          stepAuthorityHasOrigin config state env action _ row.member emitted rfl
        have signerEq : row.share.signer = config.member.signer :=
          (signers.own _ stateMem config chosen).2.2 c cMem row.share share
        have bySigner : signer = row.share.signer := congrArg Authority.descriptorSigner eq
        have byMessage : sm tx fact index = row.share.signingMessage := congrArg Authority.signingMessage eq
        have byIndex : index = row.share.inputIdx := congrArg Authority.inputIdx eq
        have armedNow := inv.armed config inNodes (signerEq ▸ bySigner ▸ inB) (node, state) stateMem atNode
        obtain ⟨classified, shares⟩ := sound _ stateMem c cMem
        obtain ⟨origin, _, here, message⟩ := shares row.share share
        rw [here.trans byIndex.symm] at message
        rw [injective _ _ _ _ _ (message.trans byMessage.symm)] at classified
        exact armedNotHot config state _ c armedNow eligible
          (classifiedExternalIsHot cfg.policy tx c.role external classified)
    · intro sent mem isTx
      rw [handed] at mem
      rcases collectHanded world node _ sent mem with old | ⟨here, kind, outcome, emitted⟩
      · exact inv.handed sent old isTx
      · refine .inr (fun config' chosen' inB => ?_)
        rw [here] at chosen'
        have same : config' = config := Option.some.inj (chosen'.symm.trans chosen)
        subst same
        obtain ⟨c, cMem, checked, eligible, _, _⟩ :=
          stepAuthorityHasOrigin config' state env action _ sent.2.member emitted rfl
        have armedNow := inv.armed config' inNodes inB (node, state) stateMem atNode
        have classified := (sound _ stateMem c cMem).1
        rw [checked, isTx] at classified
        exact armedNotHot config' state _ c armedNow eligible
          (classifiedExternalIsHot cfg.policy tx c.role external classified)

theorem freezeInv (cfg : FederationConfig) (crypto : Crypto) (pre post : List FederationAction)
    (blocking : List Digest) (tx : UnsignedTx) (fact : InputFact) (index : Nat)
    (external : (cfg.policy.destinations tx).any (fun o => !cfg.policy.escape o) = true)
    (sms : ∀ localCfg ∈ cfg.nodes, localCfg.crypto.signingMessage = crypto.signingMessage)
    (injective : ∀ target other targetFact otherFact idx,
      crypto.signingMessage target targetFact idx = crypto.signingMessage other otherFact idx → target = other)
    (armed : ∀ config ∈ cfg.nodes, config.member.signer ∈ blocking →
      ∀ p ∈ (Federation.run cfg pre).states, p.1 = config.member.node → p.2.armed = true) :
    FreezeInv cfg blocking (crypto.signingMessage tx fact index) index tx (Federation.run cfg pre)
      (Federation.run cfg (pre ++ post)) := by
  rw [← List.reverse_reverse post]
  generalize post.reverse = rev
  induction rev with
  | nil =>
    simp only [List.reverse_nil, List.append_nil]
    exact ⟨armed, fun _ _ mem => mem, fun _ mem _ => .inl mem⟩
  | cons next rest ih =>
    rw [List.reverse_cons, ← List.append_assoc, runSnoc]
    exact ih.step (thresholdInv cfg crypto.signingMessage sms _).sound (signerInv cfg _) external
      injective (stepShape cfg _ next)

/-- The freeze holds across the federation. Split a schedule into `pre ++ post` and take a
duplicate-free set `blocking` of members so large that the rest of the federation is below the
threshold. Suppose that after `pre` every node signing with a key of `blocking` is armed and
none of those keys has exposed authority for the Hot signing message of `tx` at input `index`,
and that none of those keys is extracted by the end. Then, whatever order `post` delivers
messages in and whichever links it cuts, fewer than `threshold` distinct signers are ever
counted for that message, and no node of the blocking set hands `tx` off after `pre`.

Limits. A share exposed before its guardian armed is never revoked (`DUR-8`), which is why the
hypothesis asks that the blocking set had not signed: the freeze covers only what it had not
already signed. The handoff clause speaks for the blocking set alone. For a node outside it the
core has no premise that a share verifying under a member key was made with that key, so
"no node hands the transaction off" would need an unforgeability premise the core does not
state; what is proved for them is the counting bound. The theorem is about the executable core
under the premises of `Law3` (one signing-message function, injective in the transaction); the
installed node is tied to the core by `Node.S25Agreement`. Timing and resource side channels
stay empirical. -/
theorem duressFreezeBlocksQuorum (cfg : FederationConfig) (pre post : List FederationAction)
    (blocking : List Member) (tx : UnsignedTx) (fact : InputFact) (index : Nat) (crypto : Crypto)
    (external : (cfg.policy.destinations tx).any (fun o => !cfg.policy.escape o) = true)
    (sms : ∀ localCfg ∈ cfg.nodes, localCfg.crypto.signingMessage = crypto.signingMessage)
    (injective : ∀ target other targetFact otherFact idx,
      crypto.signingMessage target targetFact idx = crypto.signingMessage other otherFact idx → target = other)
    (members : ∀ b ∈ blocking, b ∈ cfg.policy.members)
    (distinct : (blocking.map Member.signer).Nodup)
    (size : cfg.policy.members.length < blocking.length + cfg.policy.threshold)
    (armed : ∀ config ∈ cfg.nodes, config.member.signer ∈ blocking.map Member.signer →
      ∀ p ∈ (Federation.run cfg pre).states, p.1 = config.member.node → p.2.armed = true)
    (honest : ∀ b ∈ blocking, b.signer ∉ (Federation.run cfg (pre ++ post)).extractedKeys)
    (unexposed : ∀ b ∈ blocking,
      Authority.mk (crypto.signingMessage tx fact index) index b.signer ∉
        (Federation.run cfg pre).exposedAuthority) :
    let world := Federation.run cfg (pre ++ post)
    (∀ signers : List Digest, signers.Nodup →
      (∀ signer ∈ signers, countedSigner world (crypto.signingMessage tx fact index) index signer) →
      signers.length < cfg.policy.threshold) ∧
    ∀ sent ∈ world.handoffs, sent.2.member.tx = tx → sent ∈ (Federation.run cfg pre).handoffs ∨
      ∀ config, cfg.nodes.find? (fun c => c.member.node == sent.1) = some config →
        config.member.signer ∉ blocking.map Member.signer := by
  intro world
  have inv := freezeInv cfg crypto pre post (blocking.map Member.signer) tx fact index external sms
    injective armed
  have keys := signerInv cfg (pre ++ post)
  refine ⟨?_, inv.handed⟩
  intro signers nodup counted
  have apart : ∀ a ∈ signers, ∀ b ∈ blocking.map Member.signer, a ≠ b := by
    intro a aMem b bMem eq
    subst eq
    obtain ⟨m, mMem, rfl⟩ := List.mem_map.mp bMem
    rcases counted _ aMem with extracted | exposed
    · exact honest m mMem extracted
    · exact unexposed m mMem (inv.exposed _ bMem exposed)
  have within : signers ++ blocking.map Member.signer ⊆ cfg.policy.members.map Member.signer := by
    intro k mem
    rcases List.mem_append.mp mem with inSigners | inBlocking
    · rcases counted k inSigners with extracted | exposed
      · exact keys.extracted k extracted
      · exact keys.exposed _ exposed
    · obtain ⟨m, mMem, rfl⟩ := List.mem_map.mp inBlocking
      exact List.mem_map.mpr ⟨m, members m mMem, rfl⟩
  have bound := distinctSubsetLength _ _ (List.nodup_append.mpr ⟨nodup, distinct, apart⟩) within
  simp only [List.length_append, List.length_map] at bound
  omega

/-- In a valid policy the federation has `2t − 1` members, so any `t` armed members that had not
signed form a blocking set: a holder quorum that saw the Duress PIN blocks the Hot quorum. -/
theorem holderQuorumBlocks (cfg : FederationConfig) (pre post : List FederationAction)
    (blocking : List Member) (tx : UnsignedTx) (fact : InputFact) (index : Nat) (crypto : Crypto)
    (valid : cfg.policy.valid = true) (quorum : blocking.length = cfg.policy.threshold)
    (external : (cfg.policy.destinations tx).any (fun o => !cfg.policy.escape o) = true)
    (sms : ∀ localCfg ∈ cfg.nodes, localCfg.crypto.signingMessage = crypto.signingMessage)
    (injective : ∀ target other targetFact otherFact idx,
      crypto.signingMessage target targetFact idx = crypto.signingMessage other otherFact idx → target = other)
    (members : ∀ b ∈ blocking, b ∈ cfg.policy.members)
    (distinct : (blocking.map Member.signer).Nodup)
    (armed : ∀ config ∈ cfg.nodes, config.member.signer ∈ blocking.map Member.signer →
      ∀ p ∈ (Federation.run cfg pre).states, p.1 = config.member.node → p.2.armed = true)
    (honest : ∀ b ∈ blocking, b.signer ∉ (Federation.run cfg (pre ++ post)).extractedKeys)
    (unexposed : ∀ b ∈ blocking,
      Authority.mk (crypto.signingMessage tx fact index) index b.signer ∉
        (Federation.run cfg pre).exposedAuthority) :
    let world := Federation.run cfg (pre ++ post)
    (∀ signers : List Digest, signers.Nodup →
      (∀ signer ∈ signers, countedSigner world (crypto.signingMessage tx fact index) index signer) →
      signers.length < cfg.policy.threshold) ∧
    ∀ sent ∈ world.handoffs, sent.2.member.tx = tx → sent ∈ (Federation.run cfg pre).handoffs ∨
      ∀ config, cfg.nodes.find? (fun c => c.member.node == sent.1) = some config →
        config.member.signer ∉ blocking.map Member.signer := by
  refine duressFreezeBlocksQuorum cfg pre post blocking tx fact index crypto external sms injective
    members distinct ?_ armed honest unexposed
  simp only [Policy.valid, decide_eq_true_eq] at valid
  obtain ⟨_, _, two, length, _⟩ := valid
  omega

/-- The part of the effect journal a handoff rests on: the authorized rows and the proposals. -/
def NodeState.book (s : NodeState) : List PartialRow × List Proposal :=
  (s.effectJournal.rows, s.effectJournal.proposals)

@[simp] theorem publishSpendBook (cfg : Config) (s : NodeState) (req : SpendRequest) (i : HolderIntent)
    (reply : Reply) (stage propagate : Bool) :
    (s.publishSpend cfg req i reply stage propagate).state.book = s.book := by
  unfold NodeState.publishSpend
  dsimp only
  split <;> rfl

@[simp] theorem reserveSlotBook (s : NodeState) (hot escape : Digest) :
    (s.reserveSlot hot escape).book = s.book := by
  unfold NodeState.reserveSlot
  split <;> rfl

@[simp] theorem evaluatedBook (s : NodeState) (key : ReplayKey) : (s.evaluated key).book = s.book := by
  unfold NodeState.evaluated
  split <;> rfl

@[simp] theorem addReplayBook (s : NodeState) (key : ReplayKey) (pair : Option (Digest × Digest))
    (reply : Reply) : (s.addReplay key pair reply).book = s.book := rfl

@[simp] theorem retainMembersBook (s : NodeState) (members : List CheckedTx) :
    (s.retainMembers members).book = s.book := rfl

@[simp] theorem acceptanceScheduleBook (cfg : Config) (s : NodeState) (now : Nat) (hot : Option Candidate) :
    (s.acceptanceSchedule cfg now hot).book = s.book := rfl

@[simp] theorem pruneBook (cfg : Config) (s : NodeState) (env : StepEnv) : (s.prune cfg env).book = s.book := rfl

@[simp] theorem retirementBook (s : NodeState) (v : ChainView) : (s.retirementPass v).book = s.book := by
  unfold NodeState.retirementPass
  split <;> rfl

theorem admitNonceBook (cfg : Config) (s : NodeState) (env : StepEnv) (r : Request)
    (admitted : NodeState) (n : NonceRecord) (ok : s.admitNonce cfg env r = .ok (admitted, n)) :
    admitted.book = s.book := by
  unfold NodeState.admitNonce at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' (split at ok <;> try contradiction)
  all_goals (cases ok; rfl)

theorem registerSpendBook (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (hot escape : CheckedTx) (charges : List Reservation) :
    (s.registerSpend cfg env req i hot escape charges).state.book = s.book := by
  unfold NodeState.registerSpend
  simp only [Id.run]
  repeat' split
  all_goals
    (try simp only [idPure, idBind, publishSpendBook, reserveSlotBook, addReplayBook, acceptanceScheduleBook,
      retainMembersBook])
    (try rfl)

theorem freshSpendBook (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) : (s.freshSpend cfg env req i).state.book = s.book := by
  unfold NodeState.freshSpend
  simp only [Id.run]
  repeat' split
  all_goals
    (try simp only [idPure, idBind, publishSpendBook, reserveSlotBook, addReplayBook, evaluatedBook, pruneBook,
      registerSpendBook])
    (try rfl)

theorem ruleSpendBook (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (pin : PinVerdict) : (s.ruleSpend cfg env req i pin).state.book = s.book := by
  unfold NodeState.ruleSpend
  simp only [Id.run]
  repeat' split
  all_goals
    (try simp only [idPure, idBind, publishSpendBook, acceptanceScheduleBook, freshSpendBook])
    (try rfl)

theorem spendOwnerBook (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest) :
    (s.spendOwner cfg env req).state.book = s.book := by
  unfold NodeState.spendOwner NodeState.spendOwnerWith
  split
  · rfl
  · rename_i admitted nonce ok
    refine Eq.trans ?_ (admitNonceBook cfg s env _ admitted nonce ok)
    simp only [Id.run]
    repeat' split
    all_goals
      (try simp only [idPure, idBind, refuseState, relayState, ruleSpendBook])
      (try rfl)

theorem ingressSpendBook (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) : (s.ingressSpend cfg env token req).state.book = s.book := by
  unfold NodeState.ingressSpend
  split
  · rfl
  · exact spendOwnerBook cfg s env req

theorem registerRefreshBook (cfg : Config) (s : NodeState) (reg : StepEnv) (req : RefreshRequest) :
    (s.registerRefresh cfg reg req).state.book = s.book := by
  unfold NodeState.registerRefresh
  simp only [Id.run]
  repeat' split
  all_goals
    (try simp only [idPure, idBind, refuseState, relayState, addReplayBook, retainMembersBook, evaluatedBook])
    first
      | done
      | rfl
      | exact Eq.trans rfl (evaluatedBook s req.replayKey)

theorem ingressRefreshBook (cfg : Config) (s : NodeState) (env : StepEnv) (req : RefreshRequest) :
    (s.ingressRefresh cfg env req).state.book = s.book := by
  unfold NodeState.ingressRefresh
  split
  · rfl
  · rename_i admitted nonce ok
    refine Eq.trans ?_ (admitNonceBook cfg s env _ admitted nonce ok)
    simp only [Id.run]
    repeat' split
    all_goals
      (try simp only [idPure, idBind, refuseState, relayState, registerRefreshBook, pruneBook])
      (try rfl)

theorem countHolderBook (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (key : CarrierKey) (t : NodeState) (counted : s.countHolder cfg env peer key = some t) :
    t.book = s.book := by
  simp only [NodeState.countHolder, bind, Option.bind] at counted
  split at counted
  · contradiction
  · simp only at counted
    repeat' split at counted
    all_goals first
      | contradiction
      | (simp only [Option.some.injEq] at counted
         subst counted
         rfl)

theorem confirmCarrierBook (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (key : CarrierKey) :
    (s.confirmCarrier cfg env receipt key).state.book = s.book := by
  unfold NodeState.confirmCarrier
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact countHolderBook cfg s env receipt.peer key _ ‹_›

theorem finishCarrierReceiptBook (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (stale : Bool) (v : CarrierLookup) :
    (s.finishCarrierReceipt cfg env receipt stale v).state.book = s.book := by
  cases v <;> simp only [NodeState.finishCarrierReceipt]
  all_goals first | rfl | skip
  split
  · rfl
  · exact confirmCarrierBook cfg s _ _ _

theorem startAlternateBook (cfg : Config) (s : NodeState) (receipt : CarrierReceipt)
    (key : CarrierKey) (owner : SpendToken) (req : SpendRequest) (outer : Bool) :
    (s.startAlternate cfg receipt key owner req outer).state.book = s.book := by
  unfold NodeState.startAlternate
  simp only [Id.run, idPure, idBind]
  repeat' split
  all_goals rfl

theorem resolveCarrierBook (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : SpendRequest) (token : SpendToken) (stale : Bool) :
    (s.resolveCarrier cfg env peer req token stale).state.book = s.book := by
  unfold NodeState.resolveCarrier
  dsimp only
  split
  · exact startAlternateBook cfg s _ _ _ _ _
  · exact finishCarrierReceiptBook cfg s _ _ _ _

theorem completeAlternateBook (cfg : Config) (s : NodeState) (env : StepEnv)
    (claim : AlternateClaim) (unwind : Bool) :
    (s.completeAlternate cfg env claim unwind).state.book = s.book := by
  unfold NodeState.completeAlternate
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure, idBind])
  all_goals
    (try simp only [finishCarrierReceiptBook])
    (try rfl)

theorem acquireBook (cfg : Config) (s : NodeState) (token : SpendToken) :
    (s.acquire cfg token).state.book = s.book := by
  unfold NodeState.acquire
  simp only
  repeat' split
  all_goals rfl

theorem receiveRelayBook (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : Request) (token : SpendToken) :
    (s.receiveRelay cfg env peer req token).state.book = s.book := by
  cases req with
  | refresh r => exact ingressRefreshBook cfg s env r
  | spend r =>
    unfold NodeState.receiveRelay NodeState.relaySpend
    simp only [Id.run]
    repeat' split
    all_goals simp only [idPure, idBind, Transition.withoutEffects]
    all_goals
      (try simp only [resolveCarrierBook, ingressSpendBook, acquireBook])
      (try rfl)

theorem staleRelayBook (cfg : Config) (s : NodeState) (env : StepEnv) (header : ChannelHeader)
    (req : Request) (token : SpendToken) :
    (s.staleRelay cfg env header req token).state.book = s.book := by
  cases req <;> simp only [NodeState.staleRelay]
  · split
    · exact resolveCarrierBook cfg s env _ _ _ true
    · rfl
  · rfl

theorem beginRulingBook (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) : (s.beginRuling cfg env token req).state.book = s.book := by
  unfold NodeState.beginRuling
  simp only [Id.run]
  split
  · rfl
  · split
    · rfl
    · rename_i admitted n ok
      refine Eq.trans ?_ (admitNonceBook cfg s env _ admitted n ok)
      simp only [idPure, idBind]
      repeat' split
      all_goals rfl

theorem endRulingBook (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) (unwind : Bool) :
    (s.endRuling cfg env token req unwind).state.book = s.book := by
  unfold NodeState.endRuling NodeState.endRulingWith
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure, idBind])
  all_goals
    (try simp only [ruleSpendBook])
    (try rfl)

theorem appendAlertWithBook (s : NodeState) (capacity : Nat) (event : Alert) :
    (s.appendAlertWith capacity event).book = s.book := by
  unfold NodeState.appendAlertWith
  split <;> rfl

theorem recordStaleWithBook (s : NodeState) (capacity peer water : Nat) (skew : Int) :
    (s.recordStaleWith capacity peer water skew).book = s.book := by
  unfold NodeState.recordStaleWith
  simp only
  repeat' split
  all_goals first | rfl | exact appendAlertWithBook _ _ _

theorem checkChannelBook (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (next : NodeState) (ok : s.checkChannel cfg env h = .ok next) : next.book = s.book := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at ok
  dsimp only at ok
  repeat' (split at ok <;> try contradiction)
  all_goals (cases ok; rfl)

theorem checkChannelErrorBook (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader)
    (t : Transition Empty) (failed : s.checkChannel cfg env h = .error t) : t.state.book = s.book := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel at failed
  dsimp only at failed
  repeat' (split at failed <;> try contradiction)
  all_goals
    cases failed
    first
      | rfl
      | exact Eq.trans (recordStaleWithBook _ _ _ _ _) rfl

theorem dispatchBook (s : NodeState) (env : StepEnv) (id : Nat) : (s.dispatch env id).state.book = s.book := by
  unfold NodeState.dispatch
  simp only [Id.run]
  repeat' split
  all_goals rfl

theorem dispatchRelayBook (s : NodeState) (env : StepEnv) (nonce : Nonce) :
    (s.dispatchRelay env nonce).state.book = s.book := by
  unfold NodeState.dispatchRelay
  simp only
  repeat' split
  all_goals rfl

theorem recordWatchBook (cfg : Config) (s : NodeState) (env : StepEnv) (v : VerifiedTx)
    (point : Outpoint) (script : Bytes) : (s.recordWatch cfg env v point script).state.book = s.book := by
  unfold NodeState.recordWatch
  simp only
  repeat' split
  all_goals first | rfl | exact appendAlertWithBook s _ _

theorem handoffBook (cfg : Config) (s : NodeState) (env : StepEnv) (id : Nat) :
    (s.handoff cfg env id).state.book = s.book := by
  unfold NodeState.handoff
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, idBind, refuseState]
  all_goals rfl

theorem storePartialBook (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (msg : PartialMessage) : (s.storePartial cfg env peer msg).state.book = s.book := by
  unfold NodeState.storePartial
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, idBind, refuseState]
  all_goals rfl

theorem settleBook (cfg : Config) (s : NodeState) (env : StepEnv) (v : VerifiedTx) :
    (s.settle cfg env v).state.book = s.book := by
  unfold NodeState.settle
  split <;> rfl

theorem retainFailedRelayBook (s : NodeState) (env : StepEnv) (effects : List Effect) :
    (s.retainFailedRelay env effects).book = s.book := by
  unfold NodeState.retainFailedRelay
  simp only
  repeat' split
  all_goals rfl

theorem queueForBook (cfg : Config) (journal next : EffectJournal) (now : Nat) (c : Candidate)
    (recipient : NodeId) (bytes : Nat) (ok : journal.queueFor cfg now c recipient bytes = some next) :
    next.rows = journal.rows ∧ next.proposals = journal.proposals := by
  unfold EffectJournal.queueFor at ok
  dsimp only at ok
  repeat' (split at ok <;> try contradiction)
  all_goals (cases ok; exact ⟨rfl, rfl⟩)

theorem commitPartialAuthorityBook (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate)
    (journal : EffectJournal) (new : List PartialRow)
    (rows : ∀ row ∈ journal.rows, row ∈ s.effectJournal.rows ∨ row ∈ new)
    (proposals : journal.proposals = s.effectJournal.proposals) :
    (∀ row ∈ (s.commitPartialAuthority cfg env c journal new).state.effectJournal.rows,
        row ∈ s.effectJournal.rows ∨ row ∈ (s.commitPartialAuthority cfg env c journal new).effects) ∧
      (s.commitPartialAuthority cfg env c journal new).state.effectJournal.proposals =
        s.effectJournal.proposals := by
  unfold NodeState.commitPartialAuthority
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact ⟨fun row mem => .inl mem, rfl⟩
    | exact ⟨rows, proposals⟩

/-- An authorization adds only rows it emits, and no proposal. -/
theorem authorizeBook (cfg : Config) (s : NodeState) (env : StepEnv) (member : Digest) (mode : PartialMode) :
    (∀ row ∈ (s.authorize cfg env member mode).state.effectJournal.rows,
        row ∈ s.effectJournal.rows ∨ row ∈ (s.authorize cfg env member mode).effects) ∧
      (s.authorize cfg env member mode).state.effectJournal.proposals = s.effectJournal.proposals := by
  cases mode with
  | localWitness =>
    unfold NodeState.authorize
    simp only [Id.run]
    repeat' split
    all_goals simp only [idPure, idBind]
    all_goals first
      | exact ⟨fun row mem => .inl mem, rfl⟩
      | (refine commitPartialAuthorityBook _ _ _ _ _ _ ?_ rfl
         intro row mem
         exact List.mem_append.mp mem)
  | publicTransport recipient =>
    unfold NodeState.authorize
    simp only [Id.run]
    repeat' split
    all_goals simp only [idPure, idBind]
    all_goals first
      | exact ⟨fun row mem => .inl mem, rfl⟩
      | (obtain ⟨sameRows, sameProposals⟩ := queueForBook _ _ _ _ _ _ _ ‹_›
         refine commitPartialAuthorityBook _ _ _ _ _ _ ?_ sameProposals
         intro row mem
         rw [sameRows] at mem
         exact List.mem_append.mp mem)

/-- A proposal enters the journal only with the exact transaction `finalize` assembled for a
resident candidate. -/
theorem proposeBook (cfg : Config) (s : NodeState) (env : StepEnv) (member : Digest) :
    (s.propose cfg env member).state.effectJournal.rows = s.effectJournal.rows ∧
      ∀ p ∈ (s.propose cfg env member).state.effectJournal.proposals,
        p ∈ s.effectJournal.proposals ∨ ∃ c ∈ s.candidates, s.finalize cfg c = some p.evidence.exact := by
  simp only [NodeState.propose, Id.run, bind, pure, Transition.refuse]
  split
  · rename_i c found
    split
    · exact ⟨rfl, fun p mem => .inl mem⟩
    · split
      · rename_i exact assembled
        split
        · rename_i evidence _
          split
          · exact ⟨rfl, fun p mem => .inl mem⟩
          · rename_i checked
            split
            · exact ⟨rfl, fun p mem => .inl mem⟩
            · refine ⟨rfl, ?_⟩
              intro p mem
              rcases List.mem_append.mp mem with live | new
              · exact .inl (List.mem_filter.mp live).1
              · refine .inr ⟨c, List.mem_of_find?_eq_some found, ?_⟩
                simp only [List.mem_singleton] at new
                subst new
                have same : evidence.exact = exact := by
                  by_cases eq : evidence.exact = exact
                  · exact eq
                  · simp [FinalEvidence.checks, eq] at checked
                rw [assembled]
                exact congrArg some same.symm
        · exact ⟨rfl, fun p mem => .inl mem⟩
      · exact ⟨rfl, fun p mem => .inl mem⟩
  · exact ⟨rfl, fun p mem => .inl mem⟩

/-- What one step may add to the journal: rows it emits as authority, and proposals whose exact
transaction `finalize` assembled on the state before the step. -/
def BookStep (cfg : Config) (s t : NodeState) (effects : List Effect) : Prop :=
  (∀ row ∈ t.effectJournal.rows, row ∈ s.effectJournal.rows ∨ Effect.authority row ∈ effects) ∧
    ∀ p ∈ t.effectJournal.proposals, p ∈ s.effectJournal.proposals ∨
      ∃ c ∈ s.candidates, s.finalize cfg c = some p.evidence.exact

theorem BookStep.same {cfg : Config} {s t : NodeState} {effects : List Effect} (eq : t.book = s.book) :
    BookStep cfg s t effects := by
  simp only [NodeState.book, Prod.mk.injEq] at eq
  exact ⟨fun row mem => .inl (eq.1 ▸ mem), fun p mem => .inl (eq.2 ▸ mem)⟩

theorem BookStep.rebase {cfg : Config} {s t u : NodeState} {effects : List Effect}
    (step : BookStep cfg s t effects) (eq : u.book = t.book) : BookStep cfg s u effects := by
  simp only [NodeState.book, Prod.mk.injEq] at eq
  exact ⟨fun row mem => step.1 row (eq.1 ▸ mem), fun p mem => step.2 p (eq.2 ▸ mem)⟩

theorem runBook (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) :
    BookStep cfg s (Node.run cfg s env action).state (Node.run cfg s env action).effects := by
  cases action with
  | acquireSpendToken t => exact .same (acquireBook cfg s t)
  | releaseSpendToken t => exact .same rfl
  | ingressSpend token req =>
    simp only [Node.run]
    split
    · exact .same rfl
    · exact .same (ingressSpendBook cfg s env token req)
  | ingressRefresh req => exact .same (ingressRefreshBook cfg s env req)
  | rulingSpend token req phase =>
    cases phase
    · exact .same (beginRulingBook cfg s env token req)
    · exact .same (endRulingBook cfg s env token req false)
    · exact .same (endRulingBook cfg s env token req true)
  | completeAlternate claim unwind => exact .same (completeAlternateBook cfg s env claim unwind)
  | receiveRelay header req token =>
    simp only [Node.run, Node.runRelay]
    split
    · rename_i next ok
      exact .same ((receiveRelayBook cfg next env header.peer req token).trans
        (checkChannelBook cfg s env header next ok))
    · rename_i denied eq
      have first := checkChannelErrorBook cfg s env header denied eq
      split
      · exact .same ((staleRelayBook cfg denied.state env header req token).trans first)
      · exact .same first
  | deadlineTick => exact .same rfl
  | poisonLatch => exact .same rfl
  | authorizePartial member mode =>
    obtain ⟨rows, proposals⟩ := authorizeBook cfg (s.retirementPass env.preflight) env member mode
    have base := retirementBook s env.preflight
    simp only [NodeState.book, Prod.mk.injEq] at base
    refine ⟨fun row mem => ?_, fun p mem => .inl ?_⟩
    · rcases rows row mem with old | emitted
      · exact .inl (base.1 ▸ old)
      · exact .inr (List.mem_map.mpr ⟨row, emitted, rfl⟩)
    · exact base.2 ▸ proposals ▸ mem
  | dispatchPartial id => exact .same (dispatchBook s env id)
  | dispatchRelay nonce => exact .same (dispatchRelayBook s env nonce)
  | receivePartial header msg =>
    simp only [Node.run]
    split
    · rename_i next ok
      exact .same ((storePartialBook cfg next env header.peer msg).trans
        (checkChannelBook cfg s env header next ok))
    · exact .same (checkChannelErrorBook cfg s env header _ ‹_›)
  | proposeAssemble member =>
    obtain ⟨rows, proposals⟩ := proposeBook cfg s env member
    exact ⟨fun row mem => .inl (rows ▸ mem), proposals⟩
  | handoffEffect id =>
    exact .same ((handoffBook cfg _ env id).trans (retirementBook s env.preflight))
  | observeSettlement tx => exact .same (settleBook cfg s env tx)
  | prunePass => exact .same (retirementBook s env.preflight)
  | recordAlert tx point script => exact .same (recordWatchBook cfg s env tx point script)
  | pending | events _ | health => exact .same rfl

theorem finishBook (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (t : Transition Effect) (step : BookStep cfg s t.state t.effects) :
    BookStep cfg s
      (Node.commitLatches s
        ((Node.commitLedger cfg s t).state.retainFailedRelay env (Node.commitLedger cfg s t).effects) env action)
      (Node.commitLedger cfg s t).effects := by
  have ledger : BookStep cfg s (Node.commitLedger cfg s t).state (Node.commitLedger cfg s t).effects := by
    unfold Node.commitLedger
    split
    · exact step
    · exact .same rfl
  exact ledger.rebase (retainFailedRelayBook _ env _)

/-- Every step adds to the journal only rows it emits as authority and proposals `finalize`
assembled on the state it started from. -/
theorem stepBook (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) :
    BookStep cfg s (Node.step cfg s env action).state (Node.step cfg s env action).effects := by
  unfold Node.step Node.stepWith
  simp only
  apply finishBook
  split
  · exact .same (by split <;> rfl)
  · exact runBook cfg s _ action

/-- A handoff emits the exact transaction of a proposal already in the journal. -/
theorem handoffProposal (cfg : Config) (s : NodeState) (env : StepEnv) (id : Nat)
    (handoff : BackendHandoff) (emitted : handoff ∈ (s.handoff cfg env id).effects) :
    ∃ proposal ∈ s.effectJournal.proposals, proposal.evidence.exact = handoff.tx := by
  simp only [NodeState.handoff, Id.run, bind, pure, Transition.refuse] at emitted
  split at emitted
  · contradiction
  · split at emitted
    · rename_i proposal foundProposal
      split at emitted
      · split at emitted
        · contradiction
        · split at emitted
          · contradiction
          · split at emitted
            · rename_i ev _
              split at emitted
              · contradiction
              · rename_i checked
                split at emitted
                · rename_i kind _
                  have eq : handoff = ⟨kind, ev.exact, env.preflight.result⟩ := by simpa using emitted
                  have evidence : ev.exact = proposal.evidence.exact := by
                    by_cases eq : ev.exact = proposal.evidence.exact
                    · exact eq
                    · simp [FinalEvidence.checks, eq] at checked
                  subst handoff
                  exact ⟨proposal, List.mem_of_find?_eq_some foundProposal, evidence.symm⟩
                · contradiction
            · contradiction
      · contradiction
    · contradiction

theorem stepHandoffProposal (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (kind : Handoff) (tx : Finalized) (outcome : BackendResult)
    (emitted : Effect.handoff kind tx outcome ∈ (Node.step cfg s env action).effects) :
    ∃ proposal ∈ s.effectJournal.proposals, proposal.evidence.exact = tx := by
  simp only [Node.step, Node.stepWith, Node.commitLedger] at emitted
  split at emitted
  · split at emitted <;> split at emitted <;> contradiction
  · split at emitted
    · generalize env.effective s = live at emitted
      cases action <;>
        simp only [Node.run, Node.runRelay, Transition.withoutEffects, List.not_mem_nil] at emitted
      case ingressSpend token req =>
        split at emitted
        · contradiction
        · exact False.elim (relaysDoNotAuthorize _ _ emitted tx.member rfl)
      case ingressRefresh req => exact False.elim (relaysDoNotAuthorize _ _ emitted tx.member rfl)
      case rulingSpend token req phase => exact False.elim (relaysDoNotAuthorize _ _ emitted tx.member rfl)
      case receiveRelay hdr req token =>
        split at emitted
        · exact False.elim (relaysDoNotAuthorize _ _ emitted tx.member rfl)
        · split at emitted <;> contradiction
      case authorizePartial id mode =>
        obtain ⟨row, _, eq⟩ := List.mem_map.mp emitted
        contradiction
      case dispatchPartial id =>
        obtain ⟨sent, _, eq⟩ := List.mem_map.mp emitted
        contradiction
      case dispatchRelay nonce => exact False.elim (relaysDoNotAuthorize _ _ emitted tx.member rfl)
      case receivePartial hdr msg =>
        split at emitted <;> contradiction
      case handoffEffect effectId _ _ =>
        obtain ⟨handoff, used, eq⟩ := List.mem_map.mp emitted
        obtain ⟨proposal, mem, exact⟩ := handoffProposal cfg _ live effectId handoff used
        have base := retirementBook s live.preflight
        simp only [NodeState.book, Prod.mk.injEq] at base
        cases eq
        exact ⟨proposal, base.2 ▸ mem, exact⟩
    · contradiction

theorem mapMAll {α β : Type} (f : α → Option β) (items : List α) (out : List β)
    (ok : items.mapM f = some out) : ∀ x ∈ items, ∃ y, f x = some y := by
  induction items generalizing out with
  | nil =>
    intro x mem
    cases mem
  | cons a rest ih =>
    simp only [List.mapM_cons, bind, Option.bind] at ok
    cases fa : f a with
    | none => simp [fa] at ok
    | some y =>
      cases frest : rest.mapM f with
      | none => simp [fa, frest] at ok
      | some ys =>
        intro x mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ⟨y, fa⟩
        · exact ih ys frest x tail

theorem filterMapKeyNodup {α β : Type} (g : α → Option β) (keyA : α → Digest) (keyB : β → Digest)
    (items : List α) (keep : ∀ a b, g a = some b → keyB b = keyA a)
    (nodup : (items.map keyA).Nodup) :
    ((items.filterMap g).map keyB).Nodup ∧ ∀ k ∈ (items.filterMap g).map keyB, k ∈ items.map keyA := by
  induction items with
  | nil => exact ⟨List.nodup_nil, fun k mem => by cases mem⟩
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    obtain ⟨restNodup, within⟩ := ih nodup.2
    cases made : g a with
    | none =>
      rw [List.filterMap_cons_none made]
      exact ⟨restNodup, fun k mem => List.mem_cons_of_mem _ (within k mem)⟩
    | some b =>
      rw [List.filterMap_cons_some made, List.map_cons]
      refine ⟨List.nodup_cons.mpr ⟨fun again => ?_, restNodup⟩, ?_⟩
      · rw [keep a b made] at again
        exact nodup.1 (within _ again)
      · intro k mem
        rcases List.mem_cons.mp mem with rfl | tail
        · rw [keep a b made]
          exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (within k tail)

/-- A finalized transaction carries, for every input, at least `threshold` shares by distinct
member signers, each for that input and its signing message, and each either a stored peer
share or the share of one of the node's own journal rows. -/
theorem finalizeQuorum (cfg : Config) (s : NodeState) (c : Candidate) (fin : Finalized)
    (ok : s.finalize cfg c = some fin) (distinct : (cfg.policy.members.map Member.signer).Nodup) :
    fin.member = c.checked ∧
      ∀ pair ∈ c.checked.inputFacts.zipIdx, ∃ shares : List Share,
        (shares.map Share.signer).Nodup ∧ cfg.policy.threshold ≤ shares.length ∧
          ∀ share ∈ shares, share.inputIdx = pair.2 ∧
            share.signingMessage = cfg.crypto.signingMessage c.checked.tx pair.1 pair.2 ∧
            (share ∈ c.partials ∨ ∃ row ∈ s.effectJournal.rows, row.share = share) := by
  simp only [NodeState.finalize, bind, Option.bind] at ok
  split at ok
  · contradiction
  · rename_i rows made
    simp only [pure, Option.some.injEq] at ok
    subst ok
    refine ⟨rfl, ?_⟩
    intro pair mem
    obtain ⟨row, eq⟩ := mapMAll _ _ _ made pair mem
    obtain ⟨fact, idx⟩ := pair
    simp only at eq
    split at eq
    · rename_i enough
      refine ⟨_, ?_, enough, ?_⟩
      · refine (filterMapKeyNodup _ Member.signer Share.signer cfg.policy.members ?_ distinct).1
        intro m share found
        have hit := List.find?_some found
        simp only [Bool.and_eq_true, beq_iff_eq] at hit
        exact hit.1.1.2
      · intro share inEligible
        obtain ⟨m, _, found⟩ := List.mem_filterMap.mp inEligible
        have hit := List.find?_some found
        simp only [Bool.and_eq_true, beq_iff_eq] at hit
        refine ⟨hit.1.1.1, hit.1.2, ?_⟩
        rcases List.mem_append.mp (List.mem_of_find?_eq_some found) with stored | own
        · exact .inl stored
        · obtain ⟨journalRow, kept, rfl⟩ := List.mem_map.mp own
          exact .inr ⟨journalRow, (List.mem_filter.mp kept).1, rfl⟩
    · contradiction

theorem authorityOfContains (log : List Authority) (key : Authority) (held : log.contains key = true) :
    key ∈ log := by
  rw [List.contains_iff_exists_mem_beq] at held
  obtain ⟨a, mem, eq⟩ := held
  have same : key = a := by
    cases key
    cases a
    simp only [BEq.beq, instBEqAuthority.beq] at eq
    simp_all
  exact same ▸ mem

theorem foldAuthorityKeeps (effects : List Effect) (log : List Authority) (a : Authority) (mem : a ∈ log) :
    a ∈ effects.foldl (fun log e => match e with
      | .authority row => Federation.addAuthority log row.authority
      | _ => log) log := by
  induction effects generalizing log with
  | nil => exact mem
  | cons e rest ih =>
    simp only [List.foldl_cons]
    cases e with
    | authority row => exact ih _ (addAuthorityKeeps _ row.authority a mem)
    | relay | wirePartial | handoff => exact ih _ mem

/-- Authority a step emits is in the exposed log once the step is collected. -/
theorem foldAuthorityAdds (effects : List Effect) (log : List Authority) (row : PartialRow)
    (emitted : Effect.authority row ∈ effects) :
    row.authority ∈ effects.foldl (fun log e => match e with
      | .authority row => Federation.addAuthority log row.authority
      | _ => log) log := by
  induction effects generalizing log with
  | nil => cases emitted
  | cons e rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp emitted with rfl | tail
    · refine foldAuthorityKeeps rest _ _ ?_
      simp only [Federation.addAuthority]
      split
      · exact authorityOfContains _ _ ‹_›
      · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact ih _ tail

/-- Extracted keys and exposed authority only grow along a federation step. -/
theorem StepShape.grows {cfg : FederationConfig} {world next : Federation} (shape : StepShape cfg world next) :
    (∀ k ∈ world.extractedKeys, k ∈ next.extractedKeys) ∧
      ∀ a ∈ world.exposedAuthority, a ∈ next.exposedAuthority := by
  cases shape with
  | idle states exposed handed keys => exact ⟨fun k mem => keys ▸ mem, fun a mem => exposed ▸ mem⟩
  | extract key member states exposed handed keys =>
    exact ⟨fun k mem => keys ▸ List.mem_append_left _ mem, fun a mem => exposed ▸ mem⟩
  | node config node state env action chosen found states exposed handed keys =>
    exact ⟨fun k mem => keys ▸ mem, fun a mem => exposed ▸ collectKeepsAuthority world node _ a mem⟩

/-- For every input of the finalized transaction, `threshold` distinct signers are counted for
its signing message: each by authority an honest node exposed or by an extracted key. -/
def Backed (cfg : FederationConfig) (sm : SigningMessage) (world : Federation) (fin : Finalized) : Prop :=
  ∀ pair ∈ fin.member.inputFacts.zipIdx, ∃ signers : List Digest,
    signers.Nodup ∧ cfg.policy.threshold ≤ signers.length ∧
      ∀ signer ∈ signers, countedSigner world (sm fin.member.tx pair.1 pair.2) pair.2 signer

theorem Backed.mono {cfg : FederationConfig} {sm : SigningMessage} {world next : Federation}
    {fin : Finalized} (backed : Backed cfg sm world fin)
    (keys : ∀ k ∈ world.extractedKeys, k ∈ next.extractedKeys)
    (exposure : ∀ a ∈ world.exposedAuthority, a ∈ next.exposedAuthority) : Backed cfg sm next fin := by
  intro pair mem
  obtain ⟨signers, nodup, enough, counted⟩ := backed pair mem
  exact ⟨signers, nodup, enough, fun signer inSigners =>
    (counted signer inSigners).imp (keys _) (exposure _)⟩

/-- Every journal row's authority is exposed, and every journal proposal and every handoff is
backed by `threshold` distinct counted signers for each of its inputs. -/
structure BookInv (cfg : FederationConfig) (sm : SigningMessage) (world : Federation) : Prop where
  rows : ∀ p ∈ world.states, ∀ row ∈ p.2.effectJournal.rows, row.authority ∈ world.exposedAuthority
  proposals : ∀ p ∈ world.states, ∀ proposal ∈ p.2.effectJournal.proposals,
    Backed cfg sm world proposal.evidence.exact
  handed : ∀ sent ∈ world.handoffs, Backed cfg sm world sent.2

theorem BookInv.step {cfg : FederationConfig} {sm : SigningMessage} {world next : Federation}
    (inv : BookInv cfg sm world)
    (sms : ∀ config ∈ cfg.nodes, config.crypto.signingMessage = sm)
    (distinct : (cfg.policy.members.map Member.signer).Nodup)
    (unforged : ∀ p ∈ world.states, ∀ c ∈ p.2.candidates, ∀ share ∈ c.partials,
      countedSigner world share.signingMessage share.inputIdx share.signer)
    (shape : StepShape cfg world next) : BookInv cfg sm next := by
  obtain ⟨keys, exposure⟩ := shape.grows
  cases shape with
  | idle states exposed handed _ =>
    exact ⟨fun p mem row rowMem => exposure _ (inv.rows p (states ▸ mem) row rowMem),
      fun p mem proposal pMem => (inv.proposals p (states ▸ mem) proposal pMem).mono keys exposure,
      fun sent mem => (inv.handed sent (handed ▸ mem)).mono keys exposure⟩
  | extract key member states exposed handed _ =>
    exact ⟨fun p mem row rowMem => exposure _ (inv.rows p (states ▸ mem) row rowMem),
      fun p mem proposal pMem => (inv.proposals p (states ▸ mem) proposal pMem).mono keys exposure,
      fun sent mem => (inv.handed sent (handed ▸ mem)).mono keys exposure⟩
  | node config node state env action chosen found states exposed handed _ =>
    have stateMem := lookupMem found
    have inNodes := List.mem_of_find?_eq_some chosen
    have sealed := cfg.sealed config inNodes
    obtain ⟨newRows, newProposals⟩ := stepBook config state env action
    have assembledBacked : ∀ c ∈ state.candidates, ∀ fin, state.finalize config c = some fin →
        Backed cfg sm world fin := by
      intro c cMem fin assembled
      obtain ⟨member, quorum⟩ :=
        finalizeQuorum config state c fin assembled (by rw [sealed]; exact distinct)
      intro pair mem
      rw [member] at mem
      obtain ⟨shares, nodup, enough, each⟩ := quorum pair mem
      refine ⟨shares.map Share.signer, nodup, ?_, ?_⟩
      · rw [List.length_map, ← sealed]
        exact enough
      · intro signer inSigners
        obtain ⟨share, shareMem, rfl⟩ := List.mem_map.mp inSigners
        obtain ⟨atIdx, message, source⟩ := each share shareMem
        have target : countedSigner world share.signingMessage share.inputIdx share.signer := by
          rcases source with stored | ⟨row, rowMem, rfl⟩
          · exact unforged _ stateMem c cMem share stored
          · exact .inr (inv.rows _ stateMem row rowMem)
        rw [message, atIdx, sms config inNodes] at target
        rw [member]
        exact target
    refine ⟨?_, ?_, ?_⟩
    · intro p mem row rowMem
      rw [states] at mem
      rcases collectStates world node _ p mem with old | rfl
      · exact exposure _ (inv.rows p old row rowMem)
      · rcases newRows row rowMem with old | emitted
        · exact exposure _ (inv.rows _ stateMem row old)
        · rw [exposed]
          exact foldAuthorityAdds _ _ row emitted
    · intro p mem proposal pMem
      rw [states] at mem
      rcases collectStates world node _ p mem with old | rfl
      · exact (inv.proposals p old proposal pMem).mono keys exposure
      · rcases newProposals proposal pMem with old | ⟨c, cMem, assembled⟩
        · exact (inv.proposals _ stateMem proposal old).mono keys exposure
        · exact (assembledBacked c cMem _ assembled).mono keys exposure
    · intro sent mem
      rw [handed] at mem
      rcases collectHanded world node _ sent mem with old | ⟨_, kind, outcome, emitted⟩
      · exact (inv.handed sent old).mono keys exposure
      · obtain ⟨proposal, pMem, eq⟩ :=
          stepHandoffProposal config state env action kind sent.2 outcome emitted
        exact eq ▸ (inv.proposals _ stateMem proposal pMem).mono keys exposure

theorem bookInv (cfg : FederationConfig) (sm : SigningMessage)
    (sms : ∀ config ∈ cfg.nodes, config.crypto.signingMessage = sm)
    (distinct : (cfg.policy.members.map Member.signer).Nodup) (trace : List FederationAction)
    (unforged : ∀ earlier later, trace = earlier ++ later →
      ∀ p ∈ (Federation.run cfg earlier).states, ∀ c ∈ p.2.candidates, ∀ share ∈ c.partials,
        countedSigner (Federation.run cfg earlier) share.signingMessage share.inputIdx share.signer) :
    BookInv cfg sm (Federation.run cfg trace) := by
  rw [← List.reverse_reverse trace] at unforged ⊢
  generalize trace.reverse = rev at unforged ⊢
  induction rev with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro p mem row rowMem
      obtain ⟨c0, _, rfl⟩ := List.mem_map.mp mem
      simp [Node.initial] at rowMem
    · intro p mem proposal pMem
      obtain ⟨c0, _, rfl⟩ := List.mem_map.mp mem
      simp [Node.initial] at pMem
    · intro sent mem
      simp [Federation.run, Federation.initial] at mem
  | cons next rest ih =>
    rw [List.reverse_cons, runSnoc]
    have prior := ih (fun earlier later eq => unforged earlier (later ++ [next])
      (by rw [List.reverse_cons, eq, List.append_assoc]))
    exact prior.step sms distinct (unforged rest.reverse [next] (List.reverse_cons ..))
      (stepShape cfg _ next)

/-- The freeze also blocks the handoff, for every node. Under the hypotheses of
`duressFreezeBlocksQuorum`, with member signing keys pairwise distinct, no node at any point of
the schedule hands off a transaction equal to `tx` that has `fact` at input `index`.

This needs one premise the core does not supply. Its `Crypto` is abstract, and any step of a
schedule may present a `receivePartial` with any signature, so a node outside the blocking set
could be handed shares that verify without their signers ever having signed. `unforged` rules
that out: at every prefix of the schedule, each peer share a node has stored is counted, by
authority its signer exposed or by an extracted key. It stands for the unforgeability of the
signature scheme. Given it, a handoff rests on a proposal, a proposal on a finalized quorum of
`threshold` distinct member signers, and each of those on a stored peer share or on a row the
node itself authorized, so the counting bound of `duressFreezeBlocksQuorum` forbids it. -/
theorem duressFreezeBlocksHandoff (cfg : FederationConfig) (pre post : List FederationAction)
    (blocking : List Member) (tx : UnsignedTx) (fact : InputFact) (index : Nat) (crypto : Crypto)
    (external : (cfg.policy.destinations tx).any (fun o => !cfg.policy.escape o) = true)
    (sms : ∀ localCfg ∈ cfg.nodes, localCfg.crypto.signingMessage = crypto.signingMessage)
    (injective : ∀ target other targetFact otherFact idx,
      crypto.signingMessage target targetFact idx = crypto.signingMessage other otherFact idx → target = other)
    (members : ∀ b ∈ blocking, b ∈ cfg.policy.members)
    (distinct : (blocking.map Member.signer).Nodup)
    (size : cfg.policy.members.length < blocking.length + cfg.policy.threshold)
    (armed : ∀ config ∈ cfg.nodes, config.member.signer ∈ blocking.map Member.signer →
      ∀ p ∈ (Federation.run cfg pre).states, p.1 = config.member.node → p.2.armed = true)
    (honest : ∀ b ∈ blocking, b.signer ∉ (Federation.run cfg (pre ++ post)).extractedKeys)
    (unexposed : ∀ b ∈ blocking,
      Authority.mk (crypto.signingMessage tx fact index) index b.signer ∉
        (Federation.run cfg pre).exposedAuthority)
    (signersDistinct : (cfg.policy.members.map Member.signer).Nodup)
    (unforged : ∀ earlier later, pre ++ post = earlier ++ later →
      ∀ p ∈ (Federation.run cfg earlier).states, ∀ c ∈ p.2.candidates, ∀ share ∈ c.partials,
        countedSigner (Federation.run cfg earlier) share.signingMessage share.inputIdx share.signer) :
    ∀ sent ∈ (Federation.run cfg (pre ++ post)).handoffs,
      ¬(sent.2.member.tx = tx ∧ (fact, index) ∈ sent.2.member.inputFacts.zipIdx) := by
  rintro sent mem ⟨sameTx, input⟩
  obtain ⟨signers, nodup, enough, counted⟩ :=
    (bookInv cfg crypto.signingMessage sms signersDistinct (pre ++ post) unforged).handed sent mem
      (fact, index) input
  rw [sameTx] at counted
  have small := (duressFreezeBlocksQuorum cfg pre post blocking tx fact index crypto external sms
    injective members distinct size armed honest unexposed).1 signers nodup counted
  omega

end S25
