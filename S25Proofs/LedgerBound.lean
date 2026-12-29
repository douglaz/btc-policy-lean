prelude
import S25Proofs.Authority

namespace S25

def LedgerBound (cfg : Config) (s : NodeState) : Prop :=
  ledgerCharge s.hotLedger ≤ cfg.policy.hotMaxWindow

theorem commitLedgerBound (cfg : Config) (s : NodeState) (result : Transition Effect)
    (bounded : LedgerBound cfg s) :
    LedgerBound cfg (Node.commitLedger cfg s result).state := by
  unfold Node.commitLedger
  split
  · rename_i limit
    have bound := result.state.ledger.bound
    rw [limit] at bound
    exact bound
  · exact bounded

theorem failedRelayKeepsLedger (s : NodeState) (env : StepEnv) (effects : List Effect) :
    (s.retainFailedRelay env effects).ledger = s.ledger := by
  simp only [NodeState.retainFailedRelay]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem stepLedgerBound (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action)
    (bounded : LedgerBound cfg s) : LedgerBound cfg (Node.step cfg s env action).state := by
  unfold LedgerBound
  delta Node.step Node.stepWith Node.commitLatches
  simp only [NodeState.hotLedger, failedRelayKeepsLedger]
  exact commitLedgerBound cfg s _ bounded

def Federation.LedgerBound (cfg : FederationConfig) (world : Federation) : Prop :=
  ∀ node ∈ world.states, ledgerCharge node.2.hotLedger ≤ cfg.policy.hotMaxWindow

theorem lookupLedgerBound (cfg : FederationConfig) (world : Federation) (node : NodeId) (s : NodeState)
    (worldBound : world.LedgerBound cfg) (found : world.lookup node = some s) :
    ledgerCharge s.hotLedger ≤ cfg.policy.hotMaxWindow := by
  unfold Federation.lookup at found
  cases chosen : world.states.find? (fun p => p.1 == node) with
  | none => simp [chosen] at found
  | some p =>
    have mem := List.mem_of_find?_eq_some chosen
    simp [chosen] at found
    exact found ▸ worldBound _ mem

theorem applyNodeLedgerBound (cfg : FederationConfig) (world : Federation) (node : NodeId)
    (env : StepEnv) (action : Action) (worldBound : world.LedgerBound cfg) :
    (world.applyNode cfg node env action).LedgerBound cfg := by
  cases findCfg : cfg.nodes.find? (fun c => c.member.node == node) with
  | none => simpa [Federation.applyNode, findCfg] using worldBound
  | some localCfg =>
    cases findNode : world.lookup node with
    | none => simpa [Federation.applyNode, findCfg, findNode] using worldBound
    | some s =>
      intro p mem
      simp [Federation.applyNode, Federation.collect, findCfg, findNode] at mem
      obtain ⟨oldNode, oldState, wasMember, image⟩ := mem
      rw [← image]
      split
      · have configuration := cfg.sealed localCfg (List.mem_of_find?_eq_some findCfg)
        have before : LedgerBound localCfg s := by
          unfold LedgerBound
          rw [configuration]
          exact lookupLedgerBound cfg world node s worldBound findNode
        have after := stepLedgerBound localCfg s env action before
        simpa [LedgerBound, configuration] using after
      · exact worldBound _ wasMember

theorem federationLedgerBound (cfg : FederationConfig) (world : Federation)
    (action : FederationAction) (worldBound : world.LedgerBound cfg) :
    (world.step cfg action).LedgerBound cfg := by
  cases action with
  | attempt n env a => exact applyNodeLedgerBound cfg world n env a worldBound
  | deliver index header token env =>
    simp only [Federation.step]
    split
    · exact worldBound
    · exact applyNodeLedgerBound cfg _ _ _ _ worldBound
  | extract key =>
    simp only [Federation.step]
    split <;> exact worldBound

theorem foldLedgerBound (cfg : FederationConfig) (world : Federation)
    (trace : List FederationAction) (worldBound : world.LedgerBound cfg) :
    (trace.foldl (Federation.step cfg) world).LedgerBound cfg := by
  induction trace generalizing world with
  | nil => exact worldBound
  | cons action rest ih => exact ih _ (federationLedgerBound cfg world action worldBound)

theorem runLedgerBound (cfg : FederationConfig) (trace : List FederationAction) :
    (Federation.run cfg trace).LedgerBound cfg := by
  apply foldLedgerBound
  intro row mem
  obtain ⟨node, _, rfl⟩ := List.mem_map.mp mem
  exact Nat.zero_le _

def includedCharge (rows : List Reservation) (window now : Nat) (member : Digest × Nat) : Bool :=
  rows.any (fun row => trailingCharge window now member.1 row && row.charge == member.2)

theorem sumExcludesOne (rows : List Reservation) (row : Reservation) (member : row ∈ rows) :
    ledgerCharge (rows.filter (fun r => r.member != row.member)) + row.charge ≤ ledgerCharge rows := by
  induction rows with
  | nil => contradiction
  | cons h rest ih =>
    rcases List.mem_cons.mp member with same | tail
    · subst h
      have bound := filteredChargeLe rest (fun r => r.member != row.member)
      simp [ledgerCharge] at bound ⊢
      omega
    · have bound := ih tail
      by_cases eq : h.member = row.member <;> simp [ledgerCharge, eq] at bound ⊢ <;> omega

theorem chargeByOtherId (rows : List Reservation) (window now : Nat)
    (member : Digest × Nat) (removed : Digest) (other : member.1 ≠ removed) :
    includedCharge (rows.filter (fun r => r.member != removed)) window now member =
      includedCharge rows window now member := by
  apply Bool.eq_iff_iff.mpr
  simp only [includedCharge, List.any_eq_true, List.mem_filter, trailingCharge, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨row, ⟨mem, _⟩, facts⟩
    exact ⟨row, mem, facts⟩
  · rintro ⟨row, mem, facts⟩
    refine ⟨row, ⟨mem, ?_⟩, facts⟩
    have rowId : row.member = member.1 := facts.1.1.1
    simp [rowId, other]

theorem localCountedChargesBound (cohort : List (Digest × Nat)) (distinct : (cohort.map Prod.fst).Nodup)
    (rows : List Reservation) (window now : Nat) :
    (cohort.map (fun member => if includedCharge rows window now member then member.2 else 0)).sum ≤
      ledgerCharge rows := by
  induction cohort generalizing rows with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨distinctFirst, distinctRest⟩ := List.nodup_cons.mp distinct
    simp only [List.map_cons, List.sum_cons]
    cases counted : includedCharge rows window now first
    · simpa [counted] using ih distinctRest rows
    · let deduct := rows.filter (fun r => r.member != first.1)
      have same (p : Digest × Nat) (mem : p ∈ rest) :
          includedCharge deduct window now p = includedCharge rows window now p := by
        apply chargeByOtherId
        intro eq
        exact distinctFirst (eq ▸ List.mem_map_of_mem (f := Prod.fst) mem)
      have equal : rest.map (fun p => if includedCharge deduct window now p then p.2 else 0) =
          rest.map (fun p => if includedCharge rows window now p then p.2 else 0) :=
        List.map_congr_left (fun p mem => by rw [same p mem])
      have restBound := ih distinctRest deduct
      rw [equal] at restBound
      simp only [includedCharge, List.any_eq_true, trailingCharge, Bool.and_eq_true, beq_iff_eq] at counted
      obtain ⟨row, mem, ⟨⟨⟨id, _⟩, _⟩, value⟩⟩ := counted
      have bounded := sumExcludesOne rows row mem
      simp only [id, value] at bounded
      dsimp [deduct] at restBound
      simp only [ite_true]
      omega

theorem law5 (cfg : FederationConfig) : Law5 cfg := by
  intro trace honest cohort clock q world _ distinct _ _ supported
  apply composedHotBoundFromLocalAccounting cfg trace honest cohort clock q supported
  intro node _
  change (cohort.map (fun member =>
    if chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock node member then
      member.2 else 0)).sum ≤ cfg.policy.hotMaxWindow
  unfold chargedAt
  cases found : (Federation.run cfg trace).lookup node with
  | none =>
    simp [sumConstant]
  | some s =>
    have accounted := localCountedChargesBound cohort distinct s.hotLedger cfg.policy.hotWindow (clock node)
    have bound := lookupLedgerBound cfg _ node s (runLedgerBound cfg trace) found
    apply Nat.le_trans _ bound
    simpa [found, includedCharge] using accounted

/-- The coefficient of L5 for a federation of `2t − 1` nodes of which `compromised < t` are not
honest, when every cohort member is charged at `t − compromised` honest nodes. -/
theorem hotCoefficient (cfg : FederationConfig) (trace : List FederationAction) (honest : List NodeId)
    (cohort : List (Digest × Nat)) (clock : NodeId → Nat) (t compromised : Nat)
    (tolerated : compromised < t) (size : honest.length = Figures.nOf t - compromised)
    (nodes : honest.Nodup) (distinct : (cohort.map Prod.fst).Nodup)
    (members : ∀ id ∈ honest, cfg.policy.members.any (fun m => m.node == id) = true)
    (charged : ∀ id ∈ cohort, t - compromised ≤ (honest.filter (fun node =>
      chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock node id)).length) :
    (t - compromised) * (cohort.map Prod.snd).sum ≤ (Figures.nOf t - compromised) * cfg.policy.hotMaxWindow :=
  size ▸ law5 cfg trace honest cohort clock (t - compromised) nodes distinct (by omega) members charged

/-- With no compromised node the cohort's outflow is at most `(2 − 1/t) × cap`, cleared of the division. -/
theorem hotCoefficientC0 (cfg : FederationConfig) (trace : List FederationAction) (honest : List NodeId)
    (cohort : List (Digest × Nat)) (clock : NodeId → Nat) (t : Nat) (positive : 0 < t)
    (size : honest.length = Figures.nOf t) (nodes : honest.Nodup) (distinct : (cohort.map Prod.fst).Nodup)
    (members : ∀ id ∈ honest, cfg.policy.members.any (fun m => m.node == id) = true)
    (charged : ∀ id ∈ cohort, t ≤ (honest.filter (fun node =>
      chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock node id)).length) :
    t * (cohort.map Prod.snd).sum ≤ (Figures.upperMultiple * t - Figures.c0Numerator) * cfg.policy.hotMaxWindow :=
  hotCoefficient cfg trace honest cohort clock t 0 positive size nodes distinct members charged

theorem ifErrorOk (p : Prop) [Decidable p] (e : ε) (rest : Except ε α) (a : α) :
    (if p then Except.error e else rest) = .ok a ↔ ¬p ∧ rest = .ok a := by
  by_cases h : p <;> simp [h]

/-- A checked Hot member's whole charge, its destination outputs plus its miner fee, is
    within the per-transaction cap. -/
theorem checkedHotCharge (cfg : Config) (expiry : Nat) (m : RawMember) (coins : List Coin)
    (unconfirmed : List Outpoint) (c : CheckedTx)
    (ok : checkedMember cfg expiry .hot m coins unconfirmed = .ok c) :
    c.outflow + c.fee ≤ cfg.policy.hotMaxTx := by
  unfold checkedMember at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, ifErrorOk,
    Bool.not_eq_true] at ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, budget, _, classified, _, _, _, eq⟩ := ok
  cases eq
  have hot : cfg.policy.classify m.tx = some .hot := (by simpa using classified : _ ∧ _).1
  simpa [hot, show (Role.hot == Role.hot) = true from rfl] using budget

theorem idPure (x : α) : (pure x : Id α) = x := rfl

theorem idBind (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl

@[simp] theorem publishSpendLedger (cfg : Config) (s : NodeState) (req : SpendRequest) (i : HolderIntent)
    (reply : Reply) (stage propagate : Bool) :
    (s.publishSpend cfg req i reply stage propagate).state.ledger = s.ledger := by
  unfold NodeState.publishSpend
  dsimp only
  split <;> rfl

@[simp] theorem reserveSlotLedger (s : NodeState) (hot escape : Digest) :
    (s.reserveSlot hot escape).ledger = s.ledger := by
  unfold NodeState.reserveSlot
  split <;> rfl

theorem checkedRows (limit : Nat) (rows : List Reservation) (ledger : HotLedger)
    (ok : HotLedger.check limit rows = some ledger) : ledger.rows = rows := by
  unfold HotLedger.check at ok
  split at ok
  · cases ok
    rfl
  · contradiction

/-- Registration books a Hot member at its whole charge or books nothing: every row of the
    ledger it leaves was there before, was among the charges it was handed, or carries the
    member's destination outputs plus its miner fee. -/
theorem registerSpendCharge (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (i : HolderIntent) (hot escape : CheckedTx) (charges : List Reservation) (row : Reservation)
    (booked : row ∈ (s.registerSpend cfg env req i hot escape charges).state.hotLedger) :
    row ∈ s.hotLedger ∨ row ∈ charges ∨
      (row.member = hot.commitId ∧ row.charge = hot.outflow + hot.fee) := by
  unfold NodeState.registerSpend at booked
  simp only [Id.run] at booked
  repeat' split at booked
  all_goals simp only [idPure, NodeState.hotLedger, publishSpendLedger, reserveSlotLedger] at booked
  all_goals first
    | exact .inl booked
    | skip
  rename_i ledger checked
  rw [show ∀ (t : NodeState) now hot, (t.acceptanceSchedule cfg now hot).ledger = t.ledger from
    fun _ _ _ => rfl, show ∀ (t : NodeState) key pair reply, (t.addReplay key pair reply).ledger = t.ledger from
    fun _ _ _ _ => rfl, reserveSlotLedger] at booked
  change row ∈ ledger.rows at booked
  rw [checkedRows _ _ _ checked] at booked
  split at booked
  · exact .inr (.inl booked)
  · rcases List.mem_cons.mp booked with rfl | old
    · exact .inr (.inr ⟨rfl, rfl⟩)
    · exact .inr (.inl old)

/-- `law5` over whole charges: for Hot members with distinct commitment ids, each booked at
    its destination outputs plus its miner fee in the trailing window of at least `q` of the
    `honest` nodes, `q` times the total of outflow and fees is at most one window budget a
    node. Miner fees count against the window like any other value leaving the vault. A charge is
    in a node's window by the time that node reserved it, not by the time its spend is released or
    mined, so the bound is on what the nodes authorize in one window. -/
theorem law5HotCharge (cfg : FederationConfig) (trace : List FederationAction)
    (honest : List NodeId) (cohort : List CheckedTx) (clock : NodeId → Nat) (q : Nat)
    (distinctNodes : honest.Nodup) (distinct : (cohort.map CheckedTx.commitId).Nodup)
    (positive : 0 < q)
    (members : ∀ id ∈ honest, cfg.policy.members.any (fun m => m.node == id) = true)
    (supported : ∀ c ∈ cohort, q ≤ (honest.filter (fun node =>
      chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock node
        (c.commitId, c.outflow + c.fee))).length) :
    q * (cohort.map (fun c => c.outflow + c.fee)).sum ≤ honest.length * cfg.policy.hotMaxWindow := by
  have bound := law5 cfg trace honest (cohort.map (fun c => (c.commitId, c.outflow + c.fee))) clock q
    distinctNodes (by simpa [List.map_map, Function.comp_def] using distinct) positive members
    (by
      intro id mem
      obtain ⟨c, inCohort, rfl⟩ := List.mem_map.mp mem
      exact supported c inCohort)
  simpa [List.map_map, Function.comp_def] using bound

/-- The federation-wide spending bound an operator sizes the window by: the Hot value reserved
    in one trailing window, fees included, is at most `honest / q` window budgets, where
    `honest` nodes keep ledgers and each spend needs `q` of them. Spends reserved in different
    windows can still be mined close together. -/
theorem federationSpendBound (cfg : FederationConfig) (trace : List FederationAction)
    (honest : List NodeId) (cohort : List CheckedTx) (clock : NodeId → Nat) (q : Nat)
    (distinctNodes : honest.Nodup) (distinct : (cohort.map CheckedTx.commitId).Nodup)
    (positive : 0 < q)
    (members : ∀ id ∈ honest, cfg.policy.members.any (fun m => m.node == id) = true)
    (supported : ∀ c ∈ cohort, q ≤ (honest.filter (fun node =>
      chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock node
        (c.commitId, c.outflow + c.fee))).length) :
    (cohort.map (fun c => c.outflow + c.fee)).sum ≤ honest.length * cfg.policy.hotMaxWindow / q :=
  (Nat.le_div_iff_mul_le positive).mpr (by
    rw [Nat.mul_comm]
    exact law5HotCharge cfg trace honest cohort clock q distinctNodes distinct positive members supported)

/-- A clean 3-of-5 vault: five honest ledgers, three signers a spend. Three times the Hot
    value reserved in one window is at most five window budgets, so 5/3 of a window. -/
theorem threeOfFiveSpendBound (cfg : FederationConfig) (trace : List FederationAction)
    (honest : List NodeId) (cohort : List CheckedTx) (clock : NodeId → Nat)
    (five : honest.length = 5)
    (distinctNodes : honest.Nodup) (distinct : (cohort.map CheckedTx.commitId).Nodup)
    (members : ∀ id ∈ honest, cfg.policy.members.any (fun m => m.node == id) = true)
    (supported : ∀ c ∈ cohort, 3 ≤ (honest.filter (fun node =>
      chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock node
        (c.commitId, c.outflow + c.fee))).length) :
    3 * (cohort.map (fun c => c.outflow + c.fee)).sum ≤ 5 * cfg.policy.hotMaxWindow :=
  five ▸ law5HotCharge cfg trace honest cohort clock 3 distinctNodes distinct (by decide) members supported

/-- The same vault with two signing keys extracted: three honest ledgers, and one honest
    signer completes a quorum. The Hot value reserved in one window is at most three window
    budgets. -/
theorem twoExtractedSpendBound (cfg : FederationConfig) (trace : List FederationAction)
    (honest : List NodeId) (cohort : List CheckedTx) (clock : NodeId → Nat)
    (three : honest.length = 3)
    (distinctNodes : honest.Nodup) (distinct : (cohort.map CheckedTx.commitId).Nodup)
    (members : ∀ id ∈ honest, cfg.policy.members.any (fun m => m.node == id) = true)
    (supported : ∀ c ∈ cohort, 1 ≤ (honest.filter (fun node =>
      chargedAt (Federation.run cfg trace) cfg.policy.hotWindow clock node
        (c.commitId, c.outflow + c.fee))).length) :
    (cohort.map (fun c => c.outflow + c.fee)).sum ≤ 3 * cfg.policy.hotMaxWindow := by
  have bound := law5HotCharge cfg trace honest cohort clock 1 distinctNodes distinct (by decide)
    members supported
  rw [three] at bound
  omega

/-- A settlement lists no more effect ids than there are live proposals, however often
    it repeats and whatever the list held before. -/
theorem settleBounded (j : EffectJournal) (txid : Digest) :
    (j.settle txid).settlements.length ≤ (j.settle txid).proposals.length := by
  simp only [EffectJournal.settle, List.length_map]
  exact List.length_filter_le _ _

/-- A new proposal drops the entries of the proposals it retires, so the bound holds on. -/
theorem proposeKeepsSettlementBound (cfg : Config) (s : NodeState) (env : StepEnv) (member : Digest)
    (bounded : s.effectJournal.settlements.length ≤ s.effectJournal.proposals.length) :
    let j := (s.propose cfg env member).state.effectJournal
    j.settlements.length ≤ j.proposals.length := by
  intro j
  unfold j NodeState.propose
  simp only [Id.run, pure, Transition.refuse]
  repeat' split
  all_goals first
    | exact bounded
    | (simp only [List.length_map, List.length_append]
       exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_add_right _ _))

end S25
