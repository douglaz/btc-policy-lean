import S25Proofs.Bip143
import S25Proofs.Velocity
import S25Proofs.SilenceLaw
import S25Proofs.Freeze

namespace S25

structure FedCoupled (a b : FederationConfig) (l r : Federation) : Prop where
  configs : ListRel ordinaryPinTwin a.nodes b.nodes
  twins : FedTwin b l r
  left : OneRun a l
  right : OneRun b r

def emitted (cfg : FederationConfig) (w : Federation) (act : FederationAction) :=
  (w.step cfg act).observations.drop w.observations.length

theorem FedCoupled.initial {a b : FederationConfig}
    (cfgs : ListRel ordinaryPinTwin a.nodes b.nodes) :
    FedCoupled a b (Federation.initial a) (Federation.initial b) :=
  ⟨cfgs, fedInitialTwin cfgs, oneRunInitial a, oneRunInitial b⟩

theorem federation_silence_pre_horizon {a b : FederationConfig} {l r : Federation}
    (rel : FedCoupled a b l r) (act : FederationAction)
    (cl : (l.step a act).crossedCutoff = false) (cr : (r.step b act).crossedCutoff = false) :
    emitted a l act = emitted b r act ∧ FedCoupled a b (l.step a act) (r.step b act) := by
  have step := fedStepTwin rel.configs rel.twins rel.left rel.right act cl cr
  refine ⟨?_, rel.configs, step, oneRunStep _ _ _ rel.left, oneRunStep _ _ _ rel.right⟩
  unfold emitted
  rw [step.2.2, rel.twins.2.2]

theorem federation_trace_silence {a b : FederationConfig}
    (cfgs : ListRel ordinaryPinTwin a.nodes b.nodes) (trace : List FederationAction)
    (cl : (Federation.run a trace).crossedCutoff = false)
    (cr : (Federation.run b trace).crossedCutoff = false) :
    (Federation.run a trace).observations = (Federation.run b trace).observations ∧
      FedCoupled a b (Federation.run a trace) (Federation.run b trace) := by
  have prior (cfg : FederationConfig) (w : Federation) (act : FederationAction)
      (h : (w.step cfg act).crossedCutoff = false) : w.crossedCutoff = false := by
    cases e : w.crossedCutoff
    · rfl
    · rw [stepKeepsCutoff cfg w act e] at h
      contradiction
  rw [← List.reverse_reverse trace] at cl cr ⊢
  generalize trace.reverse = rev at cl cr ⊢
  induction rev with
  | nil =>
    exact ⟨rfl, FedCoupled.initial cfgs⟩
  | cons act rest ih =>
    simp only [List.reverse_cons, runSnoc] at cl cr ⊢
    have before := ih (prior _ _ _ cl) (prior _ _ _ cr)
    have after := (federation_silence_pre_horizon before.2 act cl cr).2
    exact ⟨after.twins.2.2, after⟩

/-- A concrete authority emitted by the selected member at a prefix of the schedule. -/
def Authorized (cfg : FederationConfig) (trace : List FederationAction) (m : Member)
    (row : PartialRow) : Prop :=
  ∃ earlier later env action, trace = earlier ++ .attempt m.node env action :: later ∧
    ∃ config, cfg.nodes.find? (fun c => c.member.node == m.node) = some config ∧ config.member = m ∧
      ∃ st ∈ (Federation.run cfg earlier).lookup m.node,
        Effect.authority row ∈ (Node.step config st env action).effects

theorem Authorized.lift {cfg trace m row} (h : Authorized cfg trace m row) (act : FederationAction) :
    Authorized cfg (trace ++ [act]) m row := by
  obtain ⟨earlier, later, env, action, eq, rest⟩ := h
  exact ⟨earlier, later ++ [act], env, action, by simp [eq], rest⟩

private theorem freshAuthority (cfg : FederationConfig) (w : Federation) (node : NodeId)
    (env : StepEnv) (action : Action) (a : Authority)
    (old : a ∉ w.exposedAuthority) (mem : a ∈ (w.applyNode cfg node env action).exposedAuthority) :
    ∃ config st row, cfg.nodes.find? (fun c => c.member.node == node) = some config ∧
      w.lookup node = some st ∧ Effect.authority row ∈ (Node.step config st env action).effects ∧
      a = row.authority := by
  unfold Federation.applyNode at mem
  cases chosen : cfg.nodes.find? (fun c => c.member.node == node) with
  | none => exact False.elim (old (by simpa only [chosen, Id.run, idPure] using mem))
  | some config =>
    cases found : w.lookup node with
    | none => exact False.elim (old (by simpa only [chosen, found, Id.run, idPure] using mem))
    | some st =>
      simp only [chosen, found, Id.run, idPure] at mem
      rcases collectExposed w node _ a mem with prior | ⟨row, emittedRow, eq⟩
      · exact False.elim (old prior)
      · exact ⟨config, st, row, rfl, rfl, emittedRow, eq⟩

private theorem channel_does_not_emit_authority (cfg : Config) (st : NodeState) (env : StepEnv)
    (head : ChannelHeader) (token : SpendToken) (carrier : Request ⊕ PartialMessage) (row : PartialRow) :
    Effect.authority row ∉ (Node.step cfg st env (match carrier with
      | .inl req => .receiveRelay head req token
      | .inr msg => .receivePartial head msg)).effects := by
  cases carrier <;> intro emittedRow
  all_goals
    simp only [Node.step, Node.stepWith, Node.commitLedger] at emittedRow
    split at emittedRow
    · split at emittedRow <;> contradiction
    · split at emittedRow
      · simp only [Node.run, Node.runRelay, Transition.withoutEffects] at emittedRow
        split at emittedRow
        all_goals first
          | exact relaysDoNotAuthorize _ _ emittedRow row.member rfl
          | contradiction
          | split at emittedRow <;> contradiction
      · contradiction

theorem federation_candidate_hot_bound (cfg : FederationConfig) (trace : List FederationAction) :
    ∀ p ∈ (Federation.run cfg trace).states, ∀ c ∈ p.2.candidates, c.checked.HotBound cfg.policy := by
  rw [← List.reverse_reverse trace]
  generalize trace.reverse = rev
  induction rev with
  | nil =>
    intro p mem c h
    obtain ⟨config, _, rfl⟩ := List.mem_map.mp mem
    simp [Node.initial] at h
  | cons act rest ih =>
    simp only [List.reverse_cons, runSnoc]
    cases stepShape cfg (Federation.run cfg rest.reverse) act with
    | idle states _ _ _ | extract _ _ states _ _ _ =>
      rw [states]
      exact ih
    | node config node st env action chosen found states _ _ _ =>
      intro p mem c h
      rw [states] at mem
      rcases collectStates _ _ _ _ mem with old | rfl
      · exact ih p old c h
      · rcases (stepCandWith (bounded := true) config st env action c h).1 with
          ⟨prior, priorMem, same, _⟩ | fresh
        · exact same.2 ▸ ih _ (lookupMem found) prior priorMem
        · obtain ⟨_, bound⟩ := fresh
          rw [cfg.sealed config (List.mem_of_find?_eq_some chosen)] at bound
          exact bound

theorem authority_source (cfg : FederationConfig) (trace : List FederationAction)
    (sms : ∀ c ∈ cfg.nodes, c.crypto.signingMessage = bip143SigningMessage)
    (a : Authority) (mem : a ∈ (Federation.run cfg trace).exposedAuthority) :
    ∃ m ∈ cfg.policy.members, ∃ row : PartialRow, Authorized cfg trace m row ∧
      a = row.authority ∧ a.descriptorSigner = m.signer ∧
      Covers bip143SigningMessage row.member a ∧ row.member.HotBound cfg.policy ∧
      Origin cfg trace m.node row.member := by
  rw [← List.reverse_reverse trace] at mem ⊢
  generalize trace.reverse = rev at mem ⊢
  induction rev with
  | nil => simp [Federation.run, Federation.initial] at mem
  | cons act rest ih =>
    simp only [List.reverse_cons, runSnoc] at mem ⊢
    by_cases old : a ∈ (Federation.run cfg rest.reverse).exposedAuthority
    · obtain ⟨m, mm, row, auth, eq, signer, cov, bound, src⟩ := ih old
      exact ⟨m, mm, row, auth.lift act, eq, signer, cov, bound, src.lift act⟩
    cases act with
    | extract key =>
      simp only [Federation.step] at mem
      split at mem <;> exact False.elim (old mem)
    | deliver index hdr token env =>
      simp only [Federation.step] at mem
      split at mem
      · exact False.elim (old mem)
      · rename_i frame _
        let w := Federation.run cfg rest.reverse
        let delivered := { w with inTransit := w.inTransit.eraseIdx index }
        obtain ⟨config, st, row, _, _, emittedRow, _⟩ := freshAuthority cfg delivered _ env _ a old mem
        exact False.elim (channel_does_not_emit_authority config st env _ token frame.carrier row emittedRow)
    | attempt node env action =>
      obtain ⟨config, st, row, chosen, found, emittedRow, rfl⟩ := freshAuthority cfg _ node env action a old mem
      have atNode : config.member.node = node := by simpa using List.find?_some chosen
      subst node
      have inNodes := List.mem_of_find?_eq_some chosen
      have member := config.membership
      rw [cfg.sealed config inNodes] at member
      have inv := thresholdInv cfg bip143SigningMessage sms rest.reverse
      have stateMem := lookupMem found
      obtain ⟨c, cm, checked, src, shares⟩ :=
        effectOrigin cfg _ _ _ inv config _ st stateMem env action _ row.member emittedRow rfl
      have share := shares row rfl
      have signer := ((signerInv cfg rest.reverse).own _ stateMem config chosen).2.2 c cm row.share share
      have bound := federation_candidate_hot_bound cfg rest.reverse _ stateMem c cm
      obtain ⟨_, covers⟩ := inv.sound _ stateMem c cm
      obtain ⟨pair, pm, idx, msg⟩ := covers row.share share
      refine ⟨config.member, member, row, ?_, rfl, signer, ?_, checked ▸ bound,
        src.lift (.attempt config.member.node env action)⟩
      · exact ⟨rest.reverse, [], env, action, rfl, config, chosen, rfl, st, found, emittedRow⟩
      · rw [← checked]
        exact ⟨pair, pm, idx, msg⟩

/-- Only signing pairs actually emitted along this finite run are compared. -/
def SigningDomain (cfg : FederationConfig) (trace : List FederationAction) (target : SigningRequest) : Prop :=
  ∀ m row, Authorized cfg trace m row →
    ∀ pair ∈ row.member.inputFacts.zipIdx, pair.2 = target.idx →
      let source : SigningRequest := ⟨row.member.tx, pair.1, pair.2⟩
      source.Valid ∧ source.Separated target

theorem federation_no_quorum_theft_under_reorg (cfg : FederationConfig)
    (trace : List FederationAction) (target : SigningRequest) (valid : target.Valid)
    (external : (cfg.policy.destinations target.tx).any (fun o => !cfg.policy.escape o) = true)
    (sms : ∀ c ∈ cfg.nodes, c.crypto.signingMessage = bip143SigningMessage)
    (domain : SigningDomain cfg trace target)
    (few : (Federation.run cfg trace).extractedKeys.length < cfg.policy.threshold)
    (signers : List Digest) (distinct : signers.Nodup) (enough : cfg.policy.threshold ≤ signers.length)
    (counted : ∀ k ∈ signers, countedSigner (Federation.run cfg trace)
      (bip143SigningMessage target.tx target.fact target.idx) target.idx k) :
    ∃ m ∈ cfg.policy.members, m.signer ∈ signers ∧ m.signer ∉ (Federation.run cfg trace).extractedKeys ∧
      ∃ c row, NormalOpening cfg trace m.node c ∧ Authorized cfg trace m row ∧
        row.share.signer = m.signer ∧ row.share.inputIdx = target.idx ∧
        row.share.signingMessage = bip143SigningMessage target.tx target.fact target.idx ∧
        row.member = c.checked ∧ c.checked.tx = target.tx ∧
        (∃ f, (f, target.idx) ∈ c.checked.inputFacts.zipIdx ∧ f.point = target.fact.point ∧
          f.amount = target.fact.amount ∧ f.witnessScript = target.fact.witnessScript) ∧
        outputValue (cfg.policy.destinations target.tx) + c.checked.fee ≤ cfg.policy.hotMaxTx ∧
        ∀ earlier, earlier <+: trace → ∀ st ∈ (Federation.run cfg earlier).lookup m.node,
          ∀ now, activeSpend cfg.policy now st.hotLedger ≤ cfg.policy.hotMaxWindow := by
  have honest : ∃ k ∈ signers, k ∉ (Federation.run cfg trace).extractedKeys := by
    apply Classical.byContradiction
    intro no
    have le := distinctSubsetLength signers (Federation.run cfg trace).extractedKeys distinct
      (fun k mem => Classical.byContradiction fun missing => no ⟨k, mem, missing⟩)
    omega
  obtain ⟨key, km, safe⟩ := honest
  obtain ⟨m, member, row, auth, eq, signer, ⟨pair, pm, idx, msg⟩, bound, src⟩ :=
    authority_source cfg trace sms _ ((counted key km).resolve_left safe)
  change key = m.signer at signer
  change pair.2 = target.idx at idx
  have signed : row.share.signer = m.signer := (congrArg Authority.descriptorSigner eq).symm.trans signer
  obtain ⟨wire, sep⟩ := domain m row auth pair pm idx
  obtain ⟨tx, _, point, value, script⟩ := bip143_preimage_binds_outflow_and_script wire valid sep msg
  change row.member.tx = target.tx at tx
  rcases src with ⟨c, opened, checked⟩ | ⟨role, classified, other⟩
  · have hot : c.role = .hot := by
      obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := opened
      exact h
    obtain ⟨cost, cap⟩ := bound (checked ▸ hot)
    refine ⟨m, member, signer ▸ km, signer ▸ safe, c, row, opened, auth, signed,
      (congrArg Authority.inputIdx eq).symm, (congrArg Authority.signingMessage eq).symm,
      checked.symm, (congrArg CheckedTx.tx checked).trans tx, ?_, ?_, ?_⟩
    · exact ⟨pair.1, by rw [checked, ← idx]; exact pm, point, value, script⟩
    · rw [checked, ← tx, ← cost]
      exact cap
    · intro earlier _ st found now
      exact Nat.le_trans (filteredChargeLe _ _) (lookupLedgerBound cfg _ _ _ (runLedgerBound cfg earlier) found)
  · rw [tx] at classified
    exact False.elim (other (classifiedExternalIsHot _ _ _ external classified))

end S25
