prelude
import S25Proofs.Steps

namespace S25


/-! L1 local unwinding. Two runs differ only in PIN interpretation. Their node states
agree outside the latch, the overlay deadline, the duress marks and the selected-slot
windows; `Twin` relates those fields until the first cutoff boundary. -/

/-- The node state without the PIN-dependent fields. -/
def NodeState.erase (s : NodeState) : NodeState :=
  { s with armed := false, overlayDeadline := 0, selectedSlots := [], intents := [] }

def HolderIntent.erase (i : HolderIntent) : HolderIntent := { i with localDuress := false }

def SlotTwin (slack : Nat) (l r : NodeState) (a b : SelectedSlot) : Prop :=
  a.escapeId = b.escapeId ∧ a.spendId = b.spendId ∧
    (a.windowClose = b.windowClose ∨
      (a.windowClose = l.overlayDeadline + slack ∧ b.windowClose = r.overlayDeadline + slack))

/-- Every opened-or-not Hot candidate that can still release is capped by the deadline. -/
def Dominated (cfg : Config) (s : NodeState) : Prop :=
  ∀ c ∈ s.candidates, c.role = .hot → c.wasBroadcast = false → s.ratchet ≤ c.close cfg →
    s.overlayDeadline ≤ c.fireAt - cfg.policy.epsilon

structure Twin (cfg : Config) (l r : NodeState) : Prop where
  erase : l.erase = r.erase
  intents : ListRel (fun a b => a.erase = b.erase) l.intents r.intents
  slots : ListRel (SlotTwin cfg.policy.slack l r) l.selectedSlots r.selectedSlots
  unarmed : l.armed = false → r.armed = false → l.overlayDeadline = r.overlayDeadline
  leftFirst : l.armed = true → r.armed = false → l.overlayDeadline ≤ r.overlayDeadline
  rightFirst : r.armed = true → l.armed = false → r.overlayDeadline ≤ l.overlayDeadline

/-- Before the cutoff an armed node is strictly below its deadline at `now`. -/
def Below (s : NodeState) (now : Nat) : Prop := s.armed = true → max s.ratchet now < s.overlayDeadline

theorem belowOfCutoff (s : NodeState) (now : Nat) (below : s.cutoff now = false) : Below s now := by
  intro armed
  simp only [NodeState.cutoff, armed, Bool.true_and, decide_eq_false_iff_not, Nat.not_le] at below
  exact below

theorem forall₂Filter {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (rel : ListRel R l r) (p : α → Bool) (q : β → Bool)
    (same : ∀ a b, R a b → p a = q b) : ListRel R (l.filter p) (r.filter q) := by
  induction rel with
  | nil => exact .nil
  | @cons a b _ _ head _ ih =>
    simp only [List.filter_cons, same a b head]
    split
    · exact .cons head ih
    · exact ih

theorem forall₂Map {α β : Type} {R : α → β → Prop} {γ δ : Type} {S : γ → δ → Prop} {l : List α} {r : List β} (rel : ListRel R l r)
    (f : α → γ) (g : β → δ) (same : ∀ a b, R a b → S (f a) (g b)) : ListRel S (l.map f) (r.map g) := by
  induction rel with
  | nil => exact .nil
  | cons head _ ih => exact .cons (same _ _ head) ih

theorem forall₂Any {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (rel : ListRel R l r) (p : α → Bool) (q : β → Bool)
    (same : ∀ a b, R a b → p a = q b) : l.any p = r.any q := by
  induction rel with
  | nil => rfl
  | cons head _ ih => simp only [List.any_cons, same _ _ head, ih]

theorem forall₂Find {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (rel : ListRel R l r) (p : α → Bool) (q : β → Bool)
    (same : ∀ a b, R a b → p a = q b) :
    (l.find? p = none ∧ r.find? q = none) ∨ ∃ a b, l.find? p = some a ∧ r.find? q = some b ∧ R a b := by
  induction rel with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b _ _ head _ ih =>
    simp only [List.find?_cons, same a b head]
    split
    · exact .inr ⟨a, b, rfl, rfl, head⟩
    · exact ih

theorem HolderIntent.eraseKey {i j : HolderIntent} (same : i.erase = j.erase) : i.nonceKey = j.nonceKey := by
  have key := congrArg HolderIntent.nonceKey same
  exact key

def TwinT (cfg : Config) (l r : Transition α) : Prop :=
  Twin cfg l.state r.state ∧ l.reply = r.reply ∧ l.effects = r.effects

theorem Dominated.mono {cfg : Config} {s t : NodeState} (dominated : Dominated cfg s)
    (sub : ∀ c ∈ t.candidates, c ∈ s.candidates) (ratchet : s.ratchet ≤ t.ratchet)
    (deadline : t.overlayDeadline ≤ s.overlayDeadline) : Dominated cfg t := by
  intro c mem hot fresh window
  exact Nat.le_trans deadline (dominated c (sub c mem) hot fresh (Nat.le_trans ratchet window))

/-- A transition that keeps the PIN fields and candidate set of both runs. -/
theorem Twin.update {cfg : Config} {l r l' r' : NodeState} (twin : Twin cfg l r)
    (erase : l'.erase = r'.erase) (li : l'.intents = l.intents) (ri : r'.intents = r.intents)
    (ls : l'.selectedSlots = l.selectedSlots) (rs : r'.selectedSlots = r.selectedSlots)
    (la : l'.armed = l.armed) (ra : r'.armed = r.armed)
    (ld : l'.overlayDeadline = l.overlayDeadline) (rd : r'.overlayDeadline = r.overlayDeadline) :
    Twin cfg l' r' where
  erase := erase
  intents := li ▸ ri ▸ twin.intents
  slots := by
    rw [ls, rs]
    have := twin.slots
    unfold SlotTwin at this ⊢
    rw [ld, rd]
    exact this
  unarmed := la ▸ ra ▸ ld ▸ rd ▸ twin.unarmed
  leftFirst := la ▸ ra ▸ ld ▸ rd ▸ twin.leftFirst
  rightFirst := la ▸ ra ▸ ld ▸ rd ▸ twin.rightFirst

theorem Twin.intentsChange {cfg : Config} {l r l' r' : NodeState} (twin : Twin cfg l r)
    (erase : l'.erase = r'.erase) (intents : ListRel (fun a b => a.erase = b.erase) l'.intents r'.intents)
    (ls : l'.selectedSlots = l.selectedSlots) (rs : r'.selectedSlots = r.selectedSlots)
    (la : l'.armed = l.armed) (ra : r'.armed = r.armed)
    (ld : l'.overlayDeadline = l.overlayDeadline) (rd : r'.overlayDeadline = r.overlayDeadline) :
    Twin cfg l' r' :=
  { twin.update (l' := { l' with intents := l.intents }) (r' := { r' with intents := r.intents })
      erase rfl rfl ls rs la ra ld rd with intents := intents }

theorem putIntentTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) {i j : HolderIntent}
    (same : i.erase = j.erase) : Twin cfg (l.putIntent i) (r.putIntent j) := by
  have key := HolderIntent.eraseKey same
  refine twin.intentsChange twin.erase (.cons same ?_) rfl rfl rfl rfl rfl rfl
  refine forall₂Filter twin.intents _ _ (fun a b eq => ?_)
  have other := HolderIntent.eraseKey eq
  simp only [key, other]

theorem relayTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (req : Request) (reply : Reply) :
    TwinT cfg (l.relay cfg req reply) (r.relay cfg req reply) :=
  ⟨twin, rfl, rfl⟩

theorem refuseTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (reason : Refusal) (escape : Bool) :
    TwinT cfg (Transition.refuse l reason escape : Transition α) (Transition.refuse r reason escape) :=
  ⟨twin, rfl, rfl⟩

theorem publishSpendTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (req : SpendRequest)
    {i j : HolderIntent} (same : i.erase = j.erase) (reply : Reply) (stage propagate : Bool) :
    TwinT cfg (l.publishSpend cfg req i reply stage propagate) (r.publishSpend cfg req j reply stage propagate) := by
  unfold NodeState.publishSpend
  have put := putIntentTwin twin (i := if stage then { i with ruling := false } else i.retire)
    (j := if stage then { j with ruling := false } else j.retire) (by
      cases stage <;> cases i <;> cases j <;>
        simp_all [HolderIntent.erase, HolderIntent.retire])
  cases propagate <;> first | exact relayTwin put _ _ | exact ⟨put, rfl, rfl⟩

theorem reserveSlotTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (hot escape : Digest) :
    Twin cfg (l.reserveSlot hot escape) (r.reserveSlot hot escape) := by
  have present := forall₂Any twin.slots (fun slot => slot.escapeId == escape) (fun slot => slot.escapeId == escape)
    (fun a b rel => by simp only [rel.1])
  unfold NodeState.reserveSlot
  simp only [present]
  split
  · exact twin
  · refine { twin.update (l' := { l with selectedSlots := l.selectedSlots })
        (r' := { r with selectedSlots := r.selectedSlots }) twin.erase rfl rfl rfl rfl rfl rfl rfl rfl with
      erase := twin.erase, slots := .cons ⟨rfl, rfl, .inl rfl⟩ twin.slots }

/-! One-run deadline frame. -/

def Latched (s : NodeState) : Prop := s.overlayDeadline ≤ s.ratchet

def Guarded (cfg : Config) (s : NodeState) : Prop := s.armed = true → Latched s ∨ Dominated cfg s

/-- Candidate facts the Hot-domain cap depends on. -/
def Tracked (s t : NodeState) : Prop :=
  ∀ c' ∈ t.candidates, c'.role = .hot → ∃ c ∈ s.candidates, c.role = c'.role ∧ c.fireAt = c'.fireAt ∧
    c.checked.expiry = c'.checked.expiry ∧ (c'.wasBroadcast = false → c.wasBroadcast = false)

structure Steady (cfg : Config) (s t : NodeState) : Prop where
  armed : s.armed = true → t.armed = true
  ratchet : s.ratchet ≤ t.ratchet
  deadline : s.armed = true → t.overlayDeadline ≤ s.overlayDeadline ∨ Latched t
  guard : Guarded cfg s → Guarded cfg t
  limit : t.ledger.limit = s.ledger.limit ∨ t.ledger.limit = cfg.policy.hotMaxWindow

theorem Dominated.tracked {cfg : Config} {s t : NodeState} (dominated : Dominated cfg s) (track : Tracked s t)
    (ratchet : s.ratchet ≤ t.ratchet) (deadline : t.overlayDeadline ≤ s.overlayDeadline) : Dominated cfg t := by
  intro c' mem hot fresh window
  obtain ⟨c, cMem, role, fire, expiry, broadcast⟩ := track c' mem hot
  have close : c.close cfg = c'.close cfg := by simp [Candidate.close, fire, expiry]
  have bound := dominated c cMem (role.trans hot) (broadcast fresh) (Nat.le_trans ratchet (close ▸ window))
  rw [fire] at bound
  exact Nat.le_trans deadline bound

theorem Steady.keep {cfg : Config} {s t : NodeState} (armed : t.armed = s.armed)
    (deadline : t.overlayDeadline = s.overlayDeadline) (ratchet : t.ratchet = s.ratchet) (track : Tracked s t)
    (limit : t.ledger.limit = s.ledger.limit := by rfl) : Steady cfg s t where
  limit := .inl limit
  armed := fun h => armed.trans h
  ratchet := Nat.le_of_eq ratchet.symm
  deadline := fun _ => .inl (Nat.le_of_eq deadline)
  guard := fun guarded tArmed => by
    rcases guarded (armed.symm.trans tArmed) with latched | dominated
    · exact .inl (by unfold Latched at latched ⊢; rw [deadline, ratchet]; exact latched)
    · exact .inr (dominated.tracked track (Nat.le_of_eq ratchet.symm) (Nat.le_of_eq deadline))

theorem Tracked.ofSubset {s t : NodeState} (sub : ∀ c ∈ t.candidates, c ∈ s.candidates) : Tracked s t :=
  fun c mem _ => ⟨c, sub c mem, rfl, rfl, rfl, id⟩

theorem Steady.same {cfg : Config} {s t : NodeState} (armed : t.armed = s.armed)
    (deadline : t.overlayDeadline = s.overlayDeadline) (ratchet : t.ratchet = s.ratchet)
    (candidates : t.candidates = s.candidates) (limit : t.ledger.limit = s.ledger.limit := by rfl) :
    Steady cfg s t :=
  Steady.keep armed deadline ratchet (Tracked.ofSubset (fun _ m => candidates ▸ m)) limit

theorem Steady.refl (cfg : Config) (s : NodeState) : Steady cfg s s := Steady.same rfl rfl rfl rfl

theorem Steady.trans {cfg : Config} {s t u : NodeState} (first : Steady cfg s t) (second : Steady cfg t u) :
    Steady cfg s u where
  armed := fun h => second.armed (first.armed h)
  ratchet := Nat.le_trans first.ratchet second.ratchet
  deadline := fun h => by
    rcases second.deadline (first.armed h) with lower | latched
    · rcases first.deadline h with lower' | latched'
      · exact .inl (Nat.le_trans lower lower')
      · exact .inr (Nat.le_trans lower (Nat.le_trans latched' second.ratchet))
    · exact .inr latched
  guard := fun g => second.guard (first.guard g)
  limit := by
    rcases second.limit with same | top
    · rw [same]; exact first.limit
    · exact .inr top

def DominatedBut (cfg : Config) (s : NodeState) (hot : Option Candidate) : Prop :=
  ∀ c ∈ s.candidates, (∀ h ∈ hot, c ≠ h) → c.role = .hot → c.wasBroadcast = false →
    s.ratchet ≤ c.close cfg → s.overlayDeadline ≤ c.fireAt - cfg.policy.epsilon

theorem scheduleGuard (cfg : Config) (s : NodeState) (now : Nat) (hot : Option Candidate)
    (exempt : s.armed = true → Latched s ∨ DominatedBut cfg s hot) :
    Guarded cfg (s.acceptanceSchedule cfg now hot) := by
  unfold DominatedBut at exempt
  cases hot with
  | none =>
    intro armed
    rcases exempt armed with latched | dominated
    · exact .inl (Nat.le_trans latched (Nat.le_max_left _ _))
    · refine .inr (fun c mem hot fresh window => ?_)
      exact dominated c mem (fun _ never => nomatch never) hot fresh (Nat.le_trans (Nat.le_max_left _ _) window)
  | some h =>
    have deadline : (s.acceptanceSchedule cfg now (some h)).overlayDeadline =
        if (s.armed && h.inHotDomain cfg (max s.ratchet now)) = true then
          max (min s.overlayDeadline (h.fireAt - cfg.policy.epsilon)) now else s.overlayDeadline := rfl
    have ratchet : (s.acceptanceSchedule cfg now (some h)).ratchet = max s.ratchet now := rfl
    intro tArmed
    have armed : s.armed = true := tArmed
    unfold Latched
    rw [deadline, ratchet]
    rcases exempt armed with latched | dominated
    · unfold Latched at latched
      exact .inl (by split <;> omega)
    · by_cases late : (if (s.armed && h.inHotDomain cfg (max s.ratchet now)) = true then
          max (min s.overlayDeadline (h.fireAt - cfg.policy.epsilon)) now else s.overlayDeadline) ≤
          max s.ratchet now
      · exact .inl late
      · refine .inr (fun c mem hotRole fresh window => ?_)
        change max s.ratchet now ≤ c.close cfg at window
        change _ ≤ c.fireAt - cfg.policy.epsilon
        rw [deadline]
        by_cases same : c = h
        · subst same
          have domain : c.inHotDomain cfg (max s.ratchet now) = true := by
            simp only [Candidate.inHotDomain, hotRole, fresh, window, decide_true, Bool.not_false,
              Bool.and_true]
            rfl
          simp only [armed, domain, Bool.and_self, ite_true] at late ⊢
          omega
        · have bound := dominated c mem (fun h' isH eq => same (by
              subst eq
              simp only [Option.mem_def, Option.some.injEq] at isH
              exact isH.symm)) hotRole fresh (Nat.le_trans (Nat.le_max_left _ _) window)
          split
          · rename_i taken
            simp only [taken, ite_true] at late
            omega
          · exact bound

theorem scheduleDeadline (cfg : Config) (s : NodeState) (now : Nat) (hot : Option Candidate) :
    s.armed = true → (s.acceptanceSchedule cfg now hot).overlayDeadline ≤ s.overlayDeadline ∨
      Latched (s.acceptanceSchedule cfg now hot) := by
  intro _
  unfold Latched
  cases hot with
  | none => exact .inl (Nat.le_refl _)
  | some h =>
    have deadline : (s.acceptanceSchedule cfg now (some h)).overlayDeadline =
        if (s.armed && h.inHotDomain cfg (max s.ratchet now)) = true then
          max (min s.overlayDeadline (h.fireAt - cfg.policy.epsilon)) now else s.overlayDeadline := rfl
    have ratchet : (s.acceptanceSchedule cfg now (some h)).ratchet = max s.ratchet now := rfl
    rw [deadline, ratchet]
    split <;> omega

theorem scheduleSteady (cfg : Config) (s : NodeState) (now : Nat) (hot : Option Candidate) :
    Steady cfg s (s.acceptanceSchedule cfg now hot) where
  armed := id
  ratchet := Nat.le_max_left _ _
  deadline := scheduleDeadline cfg s now hot
  guard := fun guarded => scheduleGuard cfg s now hot (fun armed =>
    (guarded armed).imp id (fun dominated c mem _ => dominated c mem))
  limit := .inl rfl

theorem holderDecisionSteady (cfg : Config) (s : NodeState) (now : Nat) (i : HolderIntent) :
    Steady cfg s (s.holderDecision cfg now i) := by
  have armed : (s.holderDecision cfg now i).armed = (s.armed || (s.matchingIntents i).any HolderIntent.localDuress) := by
    rw [holderDecisionEq]; rfl
  have ratchet : (s.holderDecision cfg now i).ratchet = max s.ratchet now := rfl
  have deadline : (s.holderDecision cfg now i).overlayDeadline =
      if s.armed = true then max (min s.overlayDeadline (s.computeDeadline cfg now (s.matchingIntents i))) now
      else s.computeDeadline cfg now (s.matchingIntents i) := by rw [holderDecisionEq]; rfl
  have computed : s.computeDeadline cfg now (s.matchingIntents i) =
      max ((s.candidates).foldl (Candidate.capDeadline cfg (max s.ratchet now))
        ((s.matchingIntents i).foldl (fun t i => if i.localDuress then min t i.firstSeen else t)
          (max s.ratchet now) + cfg.policy.duressDelay)) now := computeDeadlineEq cfg s now _
  refine ⟨fun h => by rw [armed, h, Bool.true_or], by rw [ratchet]; exact Nat.le_max_left _ _, ?_, ?_, .inl rfl⟩
  · intro wasArmed
    unfold Latched
    rw [deadline, ratchet, ite_eq_left wasArmed]
    omega
  · intro _ _
    unfold Latched
    rw [deadline, ratchet]
    by_cases late : (if s.armed = true then
        max (min s.overlayDeadline (s.computeDeadline cfg now (s.matchingIntents i))) now
      else s.computeDeadline cfg now (s.matchingIntents i)) ≤ max s.ratchet now
    · exact .inl late
    · refine .inr (fun c' mem hot fresh window => ?_)
      change max s.ratchet now ≤ c'.close cfg at window
      change _ ≤ c'.fireAt - cfg.policy.epsilon
      rw [deadline]
      obtain ⟨c, cMem, made⟩ := holderDecisionCandidates cfg s now i c' mem
      have facts : c.role = c'.role ∧ c.fireAt = c'.fireAt ∧ c.close cfg = c'.close cfg ∧
          c.wasBroadcast = c'.wasBroadcast := by
        rcases made with rfl | ⟨rfl, _, _⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
      have domain : c.inHotDomain cfg (max s.ratchet now) = true := by
        simp only [Candidate.inHotDomain, facts.1, hot, facts.2.2.2, fresh, facts.2.2.1, window,
          decide_true, Bool.not_false, Bool.and_true]
        rfl
      have cap := foldCapDominates cfg (max s.ratchet now) s.candidates
        ((s.matchingIntents i).foldl (fun t i => if i.localDuress then min t i.firstSeen else t)
          (max s.ratchet now) + cfg.policy.duressDelay) c cMem domain
      rw [facts.2.1] at cap
      rw [computed] at late ⊢
      split at late <;> split <;> first | contradiction | omega

structure PinSame (s t : NodeState) : Prop where
  armed : t.armed = s.armed
  deadline : t.overlayDeadline = s.overlayDeadline
  ratchet : t.ratchet = s.ratchet
  candidates : t.candidates = s.candidates
  limit : t.ledger.limit = s.ledger.limit

theorem PinSame.steady {cfg : Config} {s t : NodeState} (same : PinSame s t) : Steady cfg s t :=
  Steady.same same.armed same.deadline same.ratchet same.candidates same.limit

theorem PinSame.trans {s t u : NodeState} (a : PinSame s t) (b : PinSame t u) : PinSame s u :=
  ⟨b.armed.trans a.armed, b.deadline.trans a.deadline, b.ratchet.trans a.ratchet, b.candidates.trans a.candidates,
    b.limit.trans a.limit⟩

theorem PinSame.refl (s : NodeState) : PinSame s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

macro "pin_same" : tactic => `(tactic| (
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

theorem publishSpendPin (cfg : Config) (s : NodeState) (req : SpendRequest) (i : HolderIntent) (reply : Reply)
    (stage propagate : Bool) : PinSame s (s.publishSpend cfg req i reply stage propagate).state := by
  unfold NodeState.publishSpend; pin_same

theorem reserveSlotPin (s : NodeState) (hot escape : Digest) : PinSame s (s.reserveSlot hot escape) := by
  unfold NodeState.reserveSlot; pin_same

theorem evaluatedPin (s : NodeState) (key : ReplayKey) (peers : Nat) : PinSame s (s.evaluated key peers) := by
  unfold NodeState.evaluated; pin_same

theorem admitNoncePin (cfg : Config) (s : NodeState) (env : StepEnv) (r : Request) (admitted : NodeState)
    (n : NonceRecord) (ok : s.admitNonce cfg env r = .ok (admitted, n)) : PinSame s admitted := by
  unfold NodeState.admitNonce at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' (split at ok <;> try contradiction)
  all_goals (cases ok; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem authorizePin (cfg : Config) (s : NodeState) (env : StepEnv) (member : Digest) (mode : PartialMode) :
    PinSame s (s.authorize cfg env member mode).state := by
  unfold NodeState.authorize NodeState.commitPartialAuthority; simp only [Id.run]; pin_same

theorem dispatchPin (s : NodeState) (env : StepEnv) (id : Nat) : PinSame s (s.dispatch env id).state := by
  unfold NodeState.dispatch; simp only [Id.run]; pin_same

theorem dispatchRelayPin (s : NodeState) (env : StepEnv) (nonce : Nonce) :
    PinSame s (s.dispatchRelay env nonce).state := by
  unfold NodeState.dispatchRelay; simp only; pin_same

theorem proposePin (cfg : Config) (s : NodeState) (env : StepEnv) (member : Digest) :
    PinSame s (s.propose cfg env member).state := by
  unfold NodeState.propose; simp only [Id.run]; pin_same

theorem appendAlertPin (cfg : Config) (s : NodeState) (event : Alert) : PinSame s (s.appendAlert cfg event) := by
  unfold NodeState.appendAlert NodeState.appendAlertWith; pin_same

theorem recordStalePin (cfg : Config) (s : NodeState) (peer water : Nat) (skew : Int) :
    PinSame s (s.recordStale cfg peer water skew) := by
  unfold NodeState.recordStale NodeState.recordStaleWith
  simp only
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | (refine PinSame.trans ?_ (appendAlertPin cfg _ _); exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem recordWatchPin (cfg : Config) (s : NodeState) (env : StepEnv) (v : VerifiedTx) (point : Outpoint)
    (script : Bytes) : PinSame s (s.recordWatch cfg env v point script).state := by
  unfold NodeState.recordWatch
  simp only
  repeat' split
  all_goals first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact appendAlertPin cfg s _

theorem retirementPin (s : NodeState) (v : ChainView) : PinSame s (s.retirementPass v) := by
  unfold NodeState.retirementPass; pin_same

theorem retainFailedRelayPin (s : NodeState) (env : StepEnv) (effects : List Effect) :
    PinSame s (s.retainFailedRelay env effects) := by
  unfold NodeState.retainFailedRelay; simp only; pin_same

theorem Steady.pin {cfg : Config} {s t u : NodeState} (step : Steady cfg s t) (same : PinSame t u) :
    Steady cfg s u := step.trans same.steady

theorem steadyPublish {cfg : Config} {s t : NodeState} (step : Steady cfg s t) (req : SpendRequest)
    (i : HolderIntent) (reply : Reply) (stage propagate : Bool) :
    Steady cfg s (t.publishSpend cfg req i reply stage propagate).state :=
  step.pin (publishSpendPin cfg t req i reply stage propagate)

theorem steadyReserve {cfg : Config} {s t : NodeState} (step : Steady cfg s t) (hot escape : Digest) :
    Steady cfg s (t.reserveSlot hot escape) := step.pin (reserveSlotPin t hot escape)

theorem steadyAddReplay {cfg : Config} {s t : NodeState} (step : Steady cfg s t) (key : ReplayKey)
    (pair : Option (Digest × Digest)) (reply : Reply) : Steady cfg s (t.addReplay key pair reply) :=
  step.pin ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem steadyEvaluated {cfg : Config} {s t : NodeState} (step : Steady cfg s t) (key : ReplayKey) :
    Steady cfg s (t.evaluated key cfg.policy.members.length) := step.pin (evaluatedPin t key _)

theorem steadySchedule {cfg : Config} {s t : NodeState} (step : Steady cfg s t) (now : Nat)
    (hot : Option Candidate) : Steady cfg s (t.acceptanceSchedule cfg now hot) :=
  step.trans (scheduleSteady cfg t now hot)

theorem steadyRelay {cfg : Config} {s t : NodeState} (step : Steady cfg s t) (req : Request) (reply : Reply) :
    Steady cfg s (t.relay cfg req reply).state := step

theorem steadyRefuse {cfg : Config} {s t : NodeState} (step : Steady cfg s t) (reason : Refusal) (escape : Bool) :
    Steady cfg s (Transition.refuse t reason escape : Transition α).state := step

theorem steadyPrune {cfg : Config} {s t : NodeState} (step : Steady cfg s t) (env : StepEnv) :
    Steady cfg s (t.prune cfg env) :=
  step.trans (Steady.keep rfl rfl rfl (Tracked.ofSubset (pruneCandidates cfg t env)))

theorem steadyPrunedEvaluated {cfg : Config} {s t : NodeState} (step : Steady cfg s t) (env : StepEnv)
    (key : ReplayKey) (b : Bool) :
    Steady cfg s (if b then (t.prune cfg env).evaluated key cfg.policy.members.length else t.prune cfg env) := by
  split
  · exact steadyEvaluated (steadyPrune step env) key
  · exact steadyPrune step env

macro "steady_chain" : tactic => `(tactic| (
  simp only [idPure, idBind]
  repeat (first
    | with_reducible apply steadyPublish | with_reducible apply steadyReserve
    | with_reducible apply steadyAddReplay | with_reducible apply steadyEvaluated
    | with_reducible apply steadySchedule | with_reducible apply steadyRelay
    | with_reducible apply steadyRefuse | with_reducible apply steadyPrune
    | with_reducible apply steadyPrunedEvaluated)
  with_reducible exact Steady.refl _ _))

theorem checkLimit {limit : Nat} {rows : List Reservation} {ledger : HotLedger}
    (ok : HotLedger.check limit rows = some ledger) : ledger.limit = limit := by
  unfold HotLedger.check at ok
  split at ok
  · cases ok; rfl
  · contradiction

theorem registerSpendSteady (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (hot escape : CheckedTx) (charges : List Reservation)
    (escapeRole : escape.txClass ≠ .hot) :
    Steady cfg s (s.registerSpend cfg env req i hot escape charges).state := by
  unfold NodeState.registerSpend
  simp only [Id.run]
  repeat' split
  all_goals first
    | steady_chain
    | skip
  all_goals
    simp only [idPure, NodeState.reserveSlot]
    with_reducible apply steadyPublish
    split
    all_goals
    refine ⟨fun armed => armed, Nat.le_max_left _ _, fun armed => ?_, fun guarded => ?_, .inr ?_⟩
    · exact scheduleDeadline cfg _ _ _ armed
    rotate_left
    · exact checkLimit ‹_›
    apply scheduleGuard
    intro armed
    rcases guarded armed with latched | dominated
    · exact .inl latched
    · refine .inr (fun c mem other hotRole fresh window => ?_)
      change c ∈ _ :: _ :: s.candidates at mem
      simp only [List.mem_cons] at mem
      rcases mem with rfl | rfl | old
      · exact absurd rfl (other _ rfl)
      · exact absurd hotRole escapeRole
      · exact dominated c old hotRole fresh window

theorem freshSpendSteady (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) : Steady cfg s (s.freshSpend cfg env req i).state := by
  unfold NodeState.freshSpend
  simp only [Id.run]
  repeat' split
  all_goals first
    | steady_chain
    | skip
  all_goals
    simp only [idPure]
    rename_i _ _ _ _ _ _ escapeOk _
    refine Steady.trans ?_ (registerSpendSteady _ _ _ _ _ _ _ _ (by
      rw [(checkedMemberClass _ _ _ _ _ _ _ escapeOk).2]; decide))
    first
      | exact steadyEvaluated (steadyPrune (Steady.refl _ _) _) _
      | exact steadyPrune (Steady.refl _ _) _

theorem ruleSpendSteady (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (pin : PinVerdict) : Steady cfg s (s.ruleSpend cfg env req i pin).state := by
  unfold NodeState.ruleSpend
  simp only [Id.run]
  repeat' split
  all_goals first
    | steady_chain
    | (simp only [idPure]; exact freshSpendSteady _ _ _ _ _)

theorem spendOwnerWithSteady (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (pin : PinVerdict) : Steady cfg s (s.spendOwnerWith cfg env req pin).state := by
  unfold NodeState.spendOwnerWith
  split
  · exact Steady.refl cfg s
  · rename_i admitted nonce ok
    refine (admitNoncePin cfg s env _ admitted nonce ok).steady.trans ?_
    simp only [Id.run]
    repeat' split
    all_goals first
      | exact Steady.refl cfg _
      | (simp only [idPure]; exact ruleSpendSteady _ _ _ _ _ _)

theorem spendOwnerSteady (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest) :
    Steady cfg s (s.spendOwner cfg env req).state :=
  spendOwnerWithSteady cfg s env req _

theorem ingressSpendSteady (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) : Steady cfg s (s.ingressSpend cfg env token req).state := by
  unfold NodeState.ingressSpend
  split
  · exact Steady.refl cfg s
  · exact (spendOwnerSteady cfg s env req).pin ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem registerRefreshSteady (cfg : Config) (s : NodeState) (reg : StepEnv) (req : RefreshRequest) :
    Steady cfg s (s.registerRefresh cfg reg req).state := by
  unfold NodeState.registerRefresh
  simp only [Id.run]
  repeat' split
  all_goals first
    | steady_chain
    | skip
  all_goals
    simp only [idPure]
    rename_i ok _ _ _ _ _ _ _ _ _
    have role := (checkedMemberClass _ _ _ _ _ _ _ ok).2
    first
      | refine (steadyEvaluated (Steady.refl cfg s) _).trans (Steady.keep rfl rfl rfl ?_)
      | refine Steady.keep rfl rfl rfl ?_
    intro c' mem hot
    change c' ∈ _ :: _ at mem
    rcases List.mem_cons.mp mem with rfl | old
    · simp [Candidate.role, role] at hot
    · exact ⟨c', old, rfl, rfl, rfl, fun h => h⟩

theorem ingressRefreshSteady (cfg : Config) (s : NodeState) (env : StepEnv) (req : RefreshRequest) :
    Steady cfg s (s.ingressRefresh cfg env req).state := by
  unfold NodeState.ingressRefresh
  split
  · exact Steady.refl cfg s
  · rename_i admitted nonce ok
    refine (admitNoncePin cfg s env _ admitted nonce ok).steady.trans ?_
    simp only [Id.run]
    repeat' split
    all_goals first
      | steady_chain
      | (simp only [idPure]
         exact (steadyPrune (Steady.refl _ _) _).trans (registerRefreshSteady _ _ _ _))

theorem countHolderSteady (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (key : CarrierKey) (t : NodeState) (counted : s.countHolder cfg env peer key = some t) :
    Steady cfg s t := by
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
           | exact holderDecisionSteady cfg s _ _
           | (refine PinSame.steady ?_; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

theorem acquirePin (cfg : Config) (s : NodeState) (token : SpendToken) :
    PinSame s (s.acquire cfg token).state := by
  unfold NodeState.acquire
  simp only
  pin_same

theorem confirmCarrierSteady (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (key : CarrierKey) :
    Steady cfg s (s.confirmCarrier cfg env receipt key).state := by
  unfold NodeState.confirmCarrier
  dsimp only
  split
  · exact Steady.refl cfg s
  · split
    · exact Steady.refl cfg s
    · exact countHolderSteady cfg s env receipt.peer key _ ‹_›

theorem startAlternatePin (cfg : Config) (s : NodeState) (receipt : CarrierReceipt) (key : CarrierKey)
    (owner : SpendToken) (req : SpendRequest) (stale : Bool) :
    PinSame s (s.startAlternate cfg receipt key owner req stale).state := by
  unfold NodeState.startAlternate
  simp only [Id.run]
  pin_same

theorem finishCarrierReceiptSteady (cfg : Config) (s : NodeState) (env : StepEnv)
    (receipt : CarrierReceipt) (stale : Bool) (v : CarrierLookup) :
    Steady cfg s (s.finishCarrierReceipt cfg env receipt stale v).state := by
  cases v <;> simp only [NodeState.finishCarrierReceipt]
  all_goals first | exact Steady.refl cfg s | skip
  split
  · exact Steady.refl cfg s
  · exact confirmCarrierSteady cfg s _ _ _

theorem resolveCarrierSteady (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : SpendRequest) (token : SpendToken) (stale : Bool) :
    Steady cfg s (s.resolveCarrier cfg env peer req token stale).state := by
  unfold NodeState.resolveCarrier
  dsimp only
  split
  · exact (startAlternatePin cfg s _ _ token req stale).steady
  · exact finishCarrierReceiptSteady cfg s _ _ _ _

theorem completeAlternateSteady (cfg : Config) (s : NodeState) (env : StepEnv)
    (claim : AlternateClaim) (unwind : Bool) :
    Steady cfg s (s.completeAlternate cfg env claim unwind).state := by
  unfold NodeState.completeAlternate
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure])
  all_goals first
    | exact Steady.same rfl rfl rfl rfl
    | (refine Steady.trans ?_ (finishCarrierReceiptSteady cfg _ _ _ _ _); exact Steady.same rfl rfl rfl rfl)

theorem receiveRelaySteady (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (req : Request) (token : SpendToken) : Steady cfg s (s.receiveRelay cfg env peer req token).state := by
  cases req with
  | refresh r => exact ingressRefreshSteady cfg s env r
  | spend r =>
    unfold NodeState.receiveRelay NodeState.relaySpend
    simp only [Id.run]
    repeat' split
    all_goals simp only [idPure, Transition.withoutEffects]
    all_goals first
      | exact Steady.same rfl rfl rfl rfl
      | exact (Steady.same (s := s) (t := s.releaseToken token) rfl rfl rfl rfl).trans
          (resolveCarrierSteady cfg _ env peer r token false)
      | exact (acquirePin cfg s token).steady
      | exact (ingressSpendSteady cfg s env token r).trans (resolveCarrierSteady cfg _ _ peer r token false)
      | exact ((acquirePin cfg s token).steady.trans (ingressSpendSteady cfg _ env token r)).trans
          (resolveCarrierSteady cfg _ _ peer r token false)

theorem staleRelaySteady (cfg : Config) (s : NodeState) (env : StepEnv) (header : ChannelHeader)
    (req : Request) (token : SpendToken) : Steady cfg s (s.staleRelay cfg env header req token).state := by
  cases req <;> simp only [NodeState.staleRelay]
  · split
    · exact resolveCarrierSteady cfg s env _ _ _ true
    · exact Steady.refl cfg s
  · exact Steady.refl cfg s

theorem beginRulingSteady (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) : Steady cfg s (s.beginRuling cfg env token req).state := by
  unfold NodeState.beginRuling
  simp only [Id.run]
  split
  · exact Steady.refl cfg s
  · split
    · exact Steady.same rfl rfl rfl rfl
    · rename_i admitted n ok
      refine (admitNoncePin cfg s env _ admitted n ok).steady.trans ?_
      simp only [idPure]
      split
      · exact Steady.same rfl rfl rfl rfl
      · split
        · exact Steady.same rfl rfl rfl rfl
        · split <;> exact Steady.same rfl rfl rfl rfl

theorem endRulingSteady (cfg : Config) (s : NodeState) (env : StepEnv) (token : SpendToken)
    (req : SpendRequest) (unwind : Bool) : Steady cfg s (s.endRuling cfg env token req unwind).state := by
  unfold NodeState.endRuling NodeState.endRulingWith
  simp only [Id.run]
  repeat' (split <;> try simp only [idPure])
  all_goals first
    | exact Steady.same rfl rfl rfl rfl
    | (refine Steady.trans ?_ (ruleSpendSteady cfg _ _ _ _ _); exact Steady.same rfl rfl rfl rfl)

theorem updateTracked (s : NodeState) (id : Digest) (f : Candidate → Candidate)
    (keeps : ∀ c, (f c).role = c.role ∧ (f c).fireAt = c.fireAt ∧ (f c).checked.expiry = c.checked.expiry ∧
      ((f c).wasBroadcast = false → c.wasBroadcast = false)) : Tracked s (s.updateCandidate id f) := by
  intro c' mem _
  obtain ⟨c, cMem, rfl⟩ := List.mem_map.mp mem
  refine ⟨c, cMem, ?_⟩
  split
  · obtain ⟨role, fire, expiry, broadcast⟩ := keeps c
    exact ⟨role.symm, fire.symm, expiry.symm, broadcast⟩
  · exact ⟨rfl, rfl, rfl, fun h => h⟩

theorem storePartialSteady (cfg : Config) (s : NodeState) (env : StepEnv) (peer : NodeId)
    (msg : PartialMessage) : Steady cfg s (s.storePartial cfg env peer msg).state := by
  unfold NodeState.storePartial
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, refuseState]
  all_goals first
    | exact Steady.refl cfg s
    | exact Steady.keep rfl rfl rfl (updateTracked _ _ _ (fun _ => by
        split <;> exact ⟨rfl, rfl, rfl, fun h => h⟩))
    | exact Steady.keep rfl rfl rfl (Tracked.ofSubset (fun c mem => by
        simp only [NodeState.evict, NodeState.refund, HotLedger.filter, List.mem_filter] at mem
        exact mem.1))

theorem handoffSteady (cfg : Config) (s : NodeState) (env : StepEnv) (id : Nat) :
    Steady cfg s (s.handoff cfg env id).state := by
  unfold NodeState.handoff
  simp only [Id.run]
  repeat' split
  all_goals simp only [idPure, refuseState]
  all_goals first
    | exact Steady.refl cfg s
    | exact (PinSame.refl s).steady.pin ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact Steady.keep rfl rfl rfl (updateTracked _ _ _ (fun _ => ⟨rfl, rfl, rfl, fun never => nomatch never⟩))

theorem settleSteady (cfg : Config) (s : NodeState) (env : StepEnv) (v : VerifiedTx) :
    Steady cfg s (s.settle cfg env v).state := by
  unfold NodeState.settle
  split
  · exact Steady.refl cfg s
  · refine Steady.keep rfl rfl rfl (fun c' mem _ => ?_)
    obtain ⟨c, cMem, rfl⟩ := List.mem_map.mp mem
    refine ⟨c, cMem, ?_⟩
    split <;> exact ⟨rfl, rfl, rfl, fun h => h⟩

theorem checkChannelPin (cfg : Config) (s : NodeState) (env : StepEnv) (h : ChannelHeader) :
    (∀ next, s.checkChannel cfg env h = .ok next → PinSame s next) ∧
      (∀ t : Transition Empty, s.checkChannel cfg env h = .error t → PinSame s t.state) := by
  unfold NodeState.checkChannel NodeState.checkAuthenticatedChannel
  dsimp only
  constructor
  all_goals
    intro t eq
    repeat' (split at eq <;> try contradiction)
    all_goals first
      | (cases eq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      | (cases eq
         refine PinSame.trans ?_ (recordStalePin cfg _ _ _ _)
         exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem runSteady (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) :
    Steady cfg s (Node.run cfg s env action).state := by
  cases action with
  | acquireSpendToken t => exact (acquirePin cfg s t).steady
  | releaseSpendToken t => exact (PinSame.refl s).steady.pin ⟨rfl, rfl, rfl, rfl, rfl⟩
  | ingressSpend token req =>
    simp only [Node.run]
    split
    · exact Steady.refl cfg s
    · exact ingressSpendSteady cfg s env token req
  | ingressRefresh req => exact ingressRefreshSteady cfg s env req
  | rulingSpend token req phase =>
    cases phase
    · exact beginRulingSteady cfg s env token req
    · exact endRulingSteady cfg s env token req false
    · exact endRulingSteady cfg s env token req true
  | completeAlternate claim unwind => exact completeAlternateSteady cfg s env claim unwind
  | receiveRelay header req token =>
    simp only [Node.run, Node.runRelay]
    split
    · rename_i next ok
      exact ((checkChannelPin cfg s env header).1 next ok).steady.trans
        (receiveRelaySteady cfg next env header.peer req token)
    · rename_i denied eq
      have pin : Steady cfg s denied.state := ((checkChannelPin cfg s env header).2 denied eq).steady
      split
      · exact pin.trans (staleRelaySteady cfg _ env header req token)
      · exact pin
  | deadlineTick => exact (PinSame.refl s).steady.pin ⟨rfl, rfl, rfl, rfl, rfl⟩
  | poisonLatch => exact Steady.refl cfg s
  | authorizePartial member mode =>
    exact ((retirementPin s env.preflight).trans (authorizePin cfg _ env member mode)).steady
  | dispatchPartial id => exact (dispatchPin s env id).steady
  | dispatchRelay nonce => exact (dispatchRelayPin s env nonce).steady
  | receivePartial header msg =>
    simp only [Node.run]
    split
    · rename_i next ok
      exact ((checkChannelPin cfg s env header).1 next ok).steady.trans
        (storePartialSteady cfg next env header.peer msg)
    · exact ((checkChannelPin cfg s env header).2 _ ‹_›).steady
  | proposeAssemble member => exact (proposePin cfg s env member).steady
  | handoffEffect id => exact (retirementPin s env.preflight).steady.trans (handoffSteady cfg _ env id)
  | observeSettlement tx => exact settleSteady cfg s env tx
  | prunePass => exact steadyPrune (retirementPin s env.preflight).steady env
  | recordAlert tx point script => exact (recordWatchPin cfg s env tx point script).steady
  | pending | events _ | health => exact Steady.refl cfg s

theorem stepSteady (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) :
    Steady cfg s (Node.step cfg s env action).state := by
  have finish : ∀ t : Transition Effect, Steady cfg s t.state → ∀ e effects,
      Steady cfg s (Node.commitLatches s ((Node.commitLedger cfg s t).state.retainFailedRelay e effects) e action) := by
    intro t step e effects
    have ledger : Steady cfg s (Node.commitLedger cfg s t).state := by
      unfold Node.commitLedger
      split
      · exact step
      · exact Steady.refl cfg s
    have kept := ledger.pin (retainFailedRelayPin _ e effects)
    refine kept.pin ⟨?_, rfl, rfl, rfl, rfl⟩
    change (s.armed || _) = _
    cases armed : s.armed
    · rfl
    · rw [kept.armed armed]; rfl
  unfold Node.step Node.stepWith
  simp only
  apply finish
  split
  · exact (PinSame.refl s).steady.pin (by split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  · exact runSteady cfg s _ action

/-! Two-run unwinding. -/

theorem Twin.field {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (f : NodeState → α)
    (oblivious : ∀ s, f s = f s.erase) : f l = f r := by
  rw [oblivious l, oblivious r, twin.erase]

theorem Twin.candidates {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) : l.candidates = r.candidates :=
  twin.field NodeState.candidates (fun _ => rfl)

theorem Twin.ratchet {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) : l.ratchet = r.ratchet :=
  twin.field NodeState.ratchet (fun _ => rfl)

theorem Twin.pair {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (hot escape : Digest) :
    l.pair hot escape = r.pair hot escape :=
  twin.field (fun s => s.pair hot escape) (fun _ => rfl)

theorem selectedSlotTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (c : Candidate) :
    (l.selectedSlot c = none ∧ r.selectedSlot c = none) ∨
      ∃ a b, l.selectedSlot c = some a ∧ r.selectedSlot c = some b ∧ SlotTwin cfg.policy.slack l r a b := by
  unfold NodeState.selectedSlot
  have find := fun (id : Digest) => forall₂Find twin.slots (fun slot => slot.escapeId == id)
    (fun slot => slot.escapeId == id) (fun a b rel => by simp only [rel.1])
  split
  · exact find _
  · simp only [twin.pair]
    cases sib : c.pairSibling with
    | none => exact .inl ⟨rfl, rfl⟩
    | some e =>
      cases p : r.pair c.id e with
      | none => exact .inl ⟨by simp [bind, Option.bind, p], by simp [bind, Option.bind, p]⟩
      | some pr =>
        simp only [bind, Option.bind, p]
        exact find _
  · exact .inl ⟨rfl, rfl⟩

/-- Below the cutoff in both runs, every deadline-dependent prune and window test agrees. -/
theorem windowTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (now : Nat)
    (belowL : Below l now) (belowR : Below r now) (a b : SelectedSlot)
    (rel : SlotTwin cfg.policy.slack l r a b) : decide (now ≤ a.windowClose) = decide (now ≤ b.windowClose) := by
  rcases rel.2.2 with same | ⟨wa, wb⟩
  · rw [same]
  · rw [wa, wb]
    cases la : l.armed <;> cases ra : r.armed
    · rw [twin.unarmed la ra]
    · have := belowR ra; have := twin.rightFirst ra la; simp only [decide_eq_decide]; omega
    · have := belowL la; have := twin.leftFirst la ra; simp only [decide_eq_decide]; omega
    · have := belowL la; have := belowR ra; simp only [decide_eq_decide]; omega

theorem delayedKeepTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (now : Nat)
    (belowL : Below l now) (belowR : Below r now) (c : Candidate) :
    l.delayedKeep c now = r.delayedKeep c now := by
  unfold NodeState.delayedKeep
  rcases selectedSlotTwin twin c with ⟨nl, nr⟩ | ⟨a, b, la, rb, rel⟩
  · rw [nl, nr]
  · rw [la, rb]
    simp only [Option.any_some]
    exact windowTwin twin now belowL belowR a b rel

theorem armedPruneFalse (s : NodeState) (now slack : Nat) (below : Below s now) (selected : Bool) :
    (s.armed && decide (now > s.overlayDeadline + slack) && selected) = false := by
  cases armed : s.armed
  · rfl
  · have := below armed
    have late : decide (now > s.overlayDeadline + slack) = false := by simp only [decide_eq_false_iff_not]; omega
    simp [late]

theorem pruneTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv)
    (belowL : Below l env.nowEff) (belowR : Below r env.nowEff) :
    Twin cfg (l.prune cfg env) (r.prune cfg env) := by
  have keep : (fun c => (decide (env.nowEff ≤ c.checked.expiry) || l.delayedKeep c env.nowEff) &&
      !(l.armed && decide (env.nowEff > l.overlayDeadline + cfg.policy.slack) && (l.selectedSlot c).isSome)) =
      (fun c => (decide (env.nowEff ≤ c.checked.expiry) || r.delayedKeep c env.nowEff) &&
      !(r.armed && decide (env.nowEff > r.overlayDeadline + cfg.policy.slack) && (r.selectedSlot c).isSome)) := by
    funext c
    rw [delayedKeepTwin twin env.nowEff belowL belowR c, armedPruneFalse l _ _ belowL, armedPruneFalse r _ _ belowR]
  let shape := fun (e : NodeState) (keep : Candidate → Bool) =>
    (({ e with candidates := e.candidates.filter keep
               replayKeys := e.replayKeys.filter (·.live env.nowEff)
               pendingLog := e.pendingLog.filter (fun p => env.nowEff ≤ p.expiry)
               effectJournal := { e.effectJournal with
                 queue := e.effectJournal.queue.filter (fun row => env.nowEff ≤ row.row.originalDeadline)
                 relays := e.effectJournal.relays.filter (fun relay =>
                   env.relayWorkerOwnsRows || env.nowEff ≤ relay.deadline) } } :
        NodeState).refund env.rawWall).erase
  have erased : (l.prune cfg env).erase = (r.prune cfg env).erase := by
    change shape l.erase _ = shape r.erase _
    rw [twin.erase, keep]
  refine twin.intentsChange erased ?_ rfl rfl rfl rfl rfl rfl
  refine forall₂Map twin.intents _ _ (fun a b same => ?_)
  have ruling : a.ruling = b.ruling := by have h := congrArg HolderIntent.ruling same; exact h
  have mono : a.deadlineMono = b.deadlineMono := by have h := congrArg HolderIntent.deadlineMono same; exact h
  simp only [ruling, mono]
  split
  · cases a; cases b
    simp only [HolderIntent.erase, HolderIntent.retire, HolderIntent.mk.injEq] at same ⊢
    simp_all
  · exact same

theorem Below.notLatched {s : NodeState} {now : Nat} (below : Below s now) (armed : s.armed = true) :
    ¬Latched s := by
  have := below armed
  unfold Latched
  omega

theorem Steady.lower {cfg : Config} {s t : NodeState} {now : Nat} (step : Steady cfg s t) (below : Below t now)
    (armed : s.armed = true) : t.overlayDeadline ≤ s.overlayDeadline :=
  (step.deadline armed).resolve_right (below.notLatched (step.armed armed))

theorem Steady.capped {cfg : Config} {s t : NodeState} {now : Nat} (step : Steady cfg s t) (below : Below t now)
    (dominated : s.armed = true → Dominated cfg s) : t.armed = true → Dominated cfg t := fun armed =>
  ((step.guard (fun a => .inr (dominated a))) armed).resolve_left (below.notLatched armed)

theorem scheduleTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (now : Nat) (hot : Option Candidate)
    {tl tr : Nat} (belowL : Below (l.acceptanceSchedule cfg now hot) tl)
    (belowR : Below (r.acceptanceSchedule cfg now hot) tr) :
    Twin cfg (l.acceptanceSchedule cfg now hot) (r.acceptanceSchedule cfg now hot) := by
  have stepL := scheduleSteady cfg l now hot
  have stepR := scheduleSteady cfg r now hot
  have unchanged : ∀ s : NodeState, s.armed = false →
      (s.acceptanceSchedule cfg now hot).overlayDeadline = s.overlayDeadline := by
    intro s unarmed
    cases hot with
    | none => rfl
    | some h =>
      change (if (s.armed && h.inHotDomain cfg (max s.ratchet now)) = true then _ else _) = _
      simp [unarmed]
  refine ⟨congrArg (fun e : NodeState => ({ e with ratchet := max e.ratchet now } : NodeState)) twin.erase,
    twin.intents, ?_, ?_, ?_, ?_⟩
  · exact forall₂Map twin.slots _ _ (fun a b rel => ⟨rel.1, rel.2.1, .inr ⟨rfl, rfl⟩⟩)
  · intro la ra
    rw [unchanged l la, unchanged r ra]
    exact twin.unarmed la ra
  · intro la ra
    rw [unchanged r ra]
    exact Nat.le_trans (stepL.lower belowL la) (twin.leftFirst la ra)
  · intro ra la
    rw [unchanged l la]
    exact Nat.le_trans (stepR.lower belowR ra) (twin.rightFirst ra la)

theorem NodeState.eraseEq {l r : NodeState} (same : l.erase = r.erase) :
    l = { r with
      armed := l.armed
      overlayDeadline := l.overlayDeadline
      selectedSlots := l.selectedSlots
      intents := l.intents } := by
  cases l; cases r
  simp only [NodeState.erase, NodeState.mk.injEq] at same ⊢
  simp_all

theorem admitNonceTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (env : StepEnv) (req : Request) :
    (∃ reason, l.admitNonce cfg env req = .error reason ∧ r.admitNonce cfg env req = .error reason) ∨
      ∃ al ar n, l.admitNonce cfg env req = .ok (al, n) ∧ r.admitNonce cfg env req = .ok (ar, n) ∧
        Twin cfg al ar := by
  have eq := NodeState.eraseEq twin.erase
  generalize hL : l.admitNonce cfg env req = left
  generalize hR : r.admitNonce cfg env req = right
  rw [eq] at hL
  clear eq
  unfold NodeState.admitNonce at hL hR
  -- As a hypothesis, so that `simp` rewrites the condition and its `Decidable` instance together.
  have refuses : ∀ s : NodeState, s.refusesSigning = (s.lockedDown || s.poisoned) := fun _ => rfl
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, refuses] at hL hR
  repeat' split at hL
  all_goals
    subst hL
    simp only [*, ite_true, ite_false, Bool.false_eq_true] at hR
  all_goals
    subst hR
    first
      | exact .inl ⟨_, rfl, rfl⟩
      | (refine .inr ⟨_, _, _, rfl, rfl, ?_⟩
         refine twin.intentsChange ?_ ?_ rfl rfl rfl rfl rfl rfl
         · rfl
         · refine forall₂Filter twin.intents _ _ (fun a b same => ?_)
           simp only [HolderIntent.eraseKey same])

theorem Below.ofPin {s t : NodeState} {now : Nat} (same : PinSame s t) (below : Below t now) : Below s now := by
  intro armed
  have := below (same.armed ▸ armed)
  rw [same.ratchet, same.deadline] at this
  exact this

theorem HolderIntent.eraseAccepted {i j : HolderIntent} (same : i.erase = j.erase) :
    { i with localAccepted := true }.erase = { j with localAccepted := true }.erase := by
  cases i; cases j
  simp only [HolderIntent.erase, HolderIntent.mk.injEq] at same ⊢
  simp_all

theorem Twin.withPins {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) :
    Twin cfg { r with
      armed := l.armed
      overlayDeadline := l.overlayDeadline
      selectedSlots := l.selectedSlots
      intents := l.intents } r :=
  NodeState.eraseEq twin.erase ▸ twin

theorem HolderIntent.eraseEq {i j : HolderIntent} (same : i.erase = j.erase) :
    i = { j with localDuress := i.localDuress } := by
  cases i; cases j
  simp only [HolderIntent.erase, HolderIntent.mk.injEq] at same ⊢
  simp_all

theorem addReplayTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (key : ReplayKey)
    (pair : Option (Digest × Digest)) (reply : Reply) :
    Twin cfg (l.addReplay key pair reply) (r.addReplay key pair reply) :=
  twin.update (congrArg (fun e : NodeState => ({ e with replayKeys := ⟨key, pair, reply⟩ :: e.replayKeys } :
    NodeState)) twin.erase) rfl rfl rfl rfl rfl rfl rfl rfl

theorem retainMembersTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (members : List CheckedTx) :
    Twin cfg (l.retainMembers members) (r.retainMembers members) :=
  twin.update (congrArg (fun e : NodeState => e.retainMembers members) twin.erase) rfl rfl rfl rfl rfl rfl rfl rfl

theorem Below.pin {s t : NodeState} {now : Nat} (same : PinSame s t) (below : Below s now) : Below t now := by
  intro armed
  have := below (same.armed ▸ armed)
  rw [same.ratchet, same.deadline]
  exact this

theorem releaseTokenTwin {cfg : Config} {l r : NodeState} (twin : Twin cfg l r) (token : SpendToken) :
    Twin cfg (l.releaseToken token) (r.releaseToken token) :=
  twin.update (congrArg (fun e : NodeState => e.releaseToken token) twin.erase) rfl rfl rfl rfl rfl rfl rfl rfl

theorem Twin.keep {cfg : Config} {l r l' r' : NodeState} (twin : Twin cfg l r)
    (erase : l'.erase = r'.erase := by rfl) (li : l'.intents = l.intents := by rfl)
    (ri : r'.intents = r.intents := by rfl) (ls : l'.selectedSlots = l.selectedSlots := by rfl)
    (rs : r'.selectedSlots = r.selectedSlots := by rfl) (la : l'.armed = l.armed := by rfl)
    (ra : r'.armed = r.armed := by rfl) (ld : l'.overlayDeadline = l.overlayDeadline := by rfl)
    (rd : r'.overlayDeadline = r.overlayDeadline := by rfl) : Twin cfg l' r' :=
  twin.update erase li ri ls rs la ra ld rd

theorem NodeState.etaPins (r : NodeState) : r = { r with
    armed := r.armed
    overlayDeadline := r.overlayDeadline
    selectedSlots := r.selectedSlots
    intents := r.intents } := rfl

end S25
