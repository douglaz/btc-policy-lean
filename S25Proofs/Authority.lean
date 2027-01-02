prelude
import S25Proofs.Unwinding

namespace S25

private theorem HistoryFootprint.add_assoc (a b c : HistoryFootprint) :
    (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c
  simp [HistoryFootprint.add, Nat.add_assoc]

private theorem retainedFold_add (keys : List ReplayKey) (peers : Nat) (a b : HistoryFootprint) :
    keys.foldl (fun acc key => acc.add (key.retainedFootprint peers)) (a.add b) =
      a.add (keys.foldl (fun acc key => acc.add (key.retainedFootprint peers)) b) := by
  induction keys generalizing b with
  | nil => rfl
  | cons key rest ih => simp only [List.foldl_cons, HistoryFootprint.add_assoc, ih]

/-- Starting at zero, each committed evaluation maintains the zero-cost accounting fold.
    Replay leaves both sides alone. -/
theorem NodeState.evaluated_charged (s : NodeState) (key : ReplayKey) (peers : Nat)
    (prior : s.retainedHistory.charged = s.retainedHistory.evaluated.foldl
      (fun acc key => acc.add (key.retainedFootprint peers)) {}) :
    let h := (s.evaluated key peers).retainedHistory
    h.charged = h.evaluated.foldl (fun acc key => acc.add (key.retainedFootprint peers)) {} := by
  have leftZero (f : HistoryFootprint) : ({} : HistoryFootprint).add f = f := by cases f; simp [HistoryFootprint.add]
  have rightZero (f : HistoryFootprint) : f.add {} = f := by cases f; rfl
  unfold NodeState.evaluated
  split
  · exact prior
  · simpa only [RetainedHistory.charge, prior, List.foldl_cons, leftZero, rightZero] using
      (retainedFold_add s.retainedHistory.evaluated peers (key.retainedFootprint peers) {}).symm

theorem hasProvenanceIff (s : NodeState) (c : Candidate) :
    s.hasProvenance c = true ↔ c.checked ∈ s.retainedHistory.accepted := by
  simp only [NodeState.hasProvenance, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨tx, mem, rfl⟩
    exact mem
  · intro mem
    exact ⟨c.checked, mem, rfl⟩

theorem authorizedRowOrigin (cfg : Config) (s : NodeState) (env : StepEnv)
    (id : Digest) (mode : PartialMode) (row : PartialRow)
    (emitted : row ∈ (s.authorize cfg env id mode).effects) :
    ∃ c, Candidate.find s id = some c ∧ c.eligible cfg s env = true ∧
      c.checked ∈ s.retainedHistory.accepted ∧ row.member = c.checked ∧ row.share ∈ c.withheldShare := by
  cases found : Candidate.find s id with
  | none =>
    simp [NodeState.authorize, found, Transition.refuse] at emitted
    split at emitted <;> contradiction
  | some c =>
    cases allowed : c.eligible cfg s env
    · rw [authorizeIneligible cfg s env c id mode found allowed] at emitted
      contradiction
    cases accepted : s.hasProvenance c
    · have absent := fun h => Bool.false_ne_true (accepted.symm.trans ((hasProvenanceIff s c).2 h))
      rw [authorizeMissingProvenance cfg s env c id mode found absent] at emitted
      contradiction
    refine ⟨c, rfl, allowed, (hasProvenanceIff s c).1 accepted, ?_⟩
    simp [NodeState.authorize, NodeState.commitPartialAuthority, found, allowed, accepted, Transition.refuse, Id.run, pure] at emitted
    repeat' split at emitted
    all_goals first
      | contradiction
      | (simp only [List.mem_filterMap] at emitted
         obtain ⟨share, held, exactRow⟩ := emitted
         split at exactRow
         · contradiction
         · cases exactRow
           exact ⟨rfl, held⟩)

theorem handoffOrigin (cfg : Config) (s : NodeState) (env : StepEnv)
    (id : Nat) (handoff : BackendHandoff) (emitted : handoff ∈ (s.handoff cfg env id).effects) :
    ∃ c : Candidate, c ∈ s.candidates ∧ c.eligible cfg s env = true ∧ c.checked ∈ s.retainedHistory.accepted ∧
      handoff.tx.member = c.checked ∧ handoff.tx.userWitnesses = c.checked.userSigs ∧
      ∃ ev : FinalEvidence, c.finalHandoff cfg s env ev = some handoff.kind ∧ ev.exact = handoff.tx := by
  simp only [NodeState.handoff, Id.run, pure, Transition.refuse] at emitted
  split at emitted
  · contradiction
  · split at emitted
    · rename_i proposal foundProposal
      split at emitted
      · rename_i c found
        split at emitted
        · contradiction
        · rename_i current
          split at emitted
          · contradiction
          · rename_i proven
            split at emitted
            · rename_i ev gotEv
              split at emitted
              · contradiction
              · rename_i checked
                split at emitted
                · rename_i kind permitted
                  have eq : handoff = ⟨kind, ev.exact, env.preflight.result⟩ := by simpa using emitted
                  have compatible : c.checked = proposal.evidence.exact.member := by
                    by_cases eq : c.checked = proposal.evidence.exact.member
                    · exact eq
                    · simp [eq] at current
                  have eligible : c.eligible cfg s env = true := by
                    cases eq : c.eligible cfg s env <;> simp [eq] at current ⊢
                  have provenance : s.hasProvenance c = true := by simpa using proven
                  have evidence : ev.exact = proposal.evidence.exact := by
                    by_cases eq : ev.exact = proposal.evidence.exact
                    · exact eq
                    · simp [FinalEvidence.checks, eq] at checked
                  have witnesses : proposal.evidence.exact.userWitnesses = proposal.evidence.exact.member.userSigs := by
                    by_cases eq : proposal.evidence.exact.userWitnesses = proposal.evidence.exact.member.userSigs
                    · exact eq
                    · simp [FinalEvidence.checks, eq] at checked
                  subst handoff
                  exact ⟨c, List.mem_of_find?_eq_some found, eligible, (hasProvenanceIff s c).1 provenance,
                    (congrArg Finalized.member evidence).trans compatible.symm,
                    by rw [evidence, witnesses, compatible], ev, permitted, rfl⟩
                · contradiction
            · contradiction
      · contradiction
    · contradiction

theorem certificatesKeepAccepted (h : RetainedHistory)
    (entries : List (EscapeEnvelope × RetirementCertificate)) :
    (entries.foldl RetainedHistory.recordCertificate h).accepted = h.accepted := by
  induction entries generalizing h with
  | nil => rfl
  | cons entry rest ih =>
    rw [List.foldl_cons, ih]
    unfold RetainedHistory.recordCertificate
    split <;> rfl

theorem retirementKeepsAccepted (s : NodeState) (view : ChainView) :
    (s.retirementPass view).retainedHistory.accepted = s.retainedHistory.accepted := by
  simp only [NodeState.retirementPass]
  split
  · rfl
  · exact certificatesKeepAccepted _ _

@[simp] theorem retirementCandidates (s : NodeState) (v : ChainView) :
    (s.retirementPass v).candidates = s.candidates := by
  unfold NodeState.retirementPass
  split <;> rfl

theorem retirementKeepsArm (s : NodeState) (view : ChainView) :
    (s.retirementPass view).armed = s.armed := by
  simp only [NodeState.retirementPass]
  split <;> rfl

def EligibleOrigin (cfg : Config) (s : NodeState) (env : StepEnv) (e : Effect) (tx : CheckedTx) : Prop :=
  let checked := s.retirementPass env.preflight
  ∃ c : Candidate, c ∈ s.candidates ∧ c.checked = tx ∧ c.eligible cfg checked env = true ∧
    c.checked ∈ s.retainedHistory.accepted ∧
      match e with
      | .authority row => row.share ∈ c.withheldShare
      | .handoff kind exactTx _ =>
        exactTx.userWitnesses = tx.userSigs ∧ ∃ ev : FinalEvidence, c.finalHandoff cfg checked env ev = some kind ∧ ev.exact = exactTx
      | _ => True

theorem relaysDoNotAuthorize (T : Transition RelayDelivery) (e : Effect)
    (emitted : e ∈ (T.mapEffects (fun r => .relay r.recipient r.request r.wireBytes)).effects)
    (tx : CheckedTx) (authority : tx ∈ e.authorizedMember) : False := by
  obtain ⟨relay, _, rfl⟩ := List.mem_map.mp emitted
  contradiction

theorem runAuthorityHasOrigin (cfg : Config) (s : NodeState) (env : StepEnv)
    (action : Action) (e : Effect) (tx : CheckedTx)
    (emitted : e ∈ (Node.run cfg s env action).effects) (authority : tx ∈ e.authorizedMember) :
    EligibleOrigin cfg s env e tx := by
  cases action <;> simp only [Node.run, Node.runRelay, Transition.withoutEffects, List.not_mem_nil] at emitted
  case ingressSpend token req =>
    split at emitted
    · contradiction
    · exact False.elim (relaysDoNotAuthorize _ e emitted tx authority)
  case ingressRefresh req => exact False.elim (relaysDoNotAuthorize _ e emitted tx authority)
  case rulingSpend token req phase =>
    exact False.elim (relaysDoNotAuthorize _ e emitted tx authority)
  case receiveRelay hdr req token =>
    split at emitted
    · exact False.elim (relaysDoNotAuthorize _ e emitted tx authority)
    · split at emitted <;> contradiction
  case authorizePartial id mode =>
    obtain ⟨row, used, rfl⟩ := List.mem_map.mp emitted
    obtain ⟨c, found, ready, provenance, exactMember, held⟩ := authorizedRowOrigin cfg _ env id mode row used
    rw [retirementKeepsAccepted] at provenance
    have mem := List.mem_of_find?_eq_some found
    rw [retirementCandidates] at mem
    exact ⟨c, mem, exactMember.symm.trans (Option.some.inj authority), ready, provenance, held⟩
  case dispatchPartial id =>
    obtain ⟨sent, _, rfl⟩ := List.mem_map.mp emitted
    contradiction
  case dispatchRelay nonce => exact False.elim (relaysDoNotAuthorize _ e emitted tx authority)
  case receivePartial hdr msg =>
    split at emitted <;> contradiction
  case handoffEffect id =>
    obtain ⟨handoff, used, rfl⟩ := List.mem_map.mp emitted
    obtain ⟨c, mem, ready, provenance, exactMember, witnesses, certified⟩ := handoffOrigin cfg _ env id handoff used
    rw [retirementKeepsAccepted] at provenance
    rw [retirementCandidates] at mem
    have eq : c.checked = tx := exactMember.symm.trans (Option.some.inj authority)
    exact ⟨c, mem, eq, ready, provenance, by rw [← eq]; exact witnesses, certified⟩

theorem stepAuthorityHasOrigin (cfg : Config) (s : NodeState) (env : StepEnv)
    (action : Action) (e : Effect) (tx : CheckedTx)
    (emitted : e ∈ (Node.step cfg s env action).effects) (authority : tx ∈ e.authorizedMember) :
    EligibleOrigin cfg s (env.effective s) e tx := by
  simp only [Node.step, Node.stepWith, Node.commitLedger] at emitted
  split at emitted
  · split at emitted <;> split at emitted <;> contradiction
  · split at emitted
    · exact runAuthorityHasOrigin cfg s _ action e tx emitted authority
    · contradiction

theorem admitNoncePoisoned (cfg : Config) (s : NodeState) (env : StepEnv) (r : Request) (poison : s.poisoned = true) :
    s.admitNonce cfg env r = .error .lockdown := by
  simp [NodeState.admitNonce, NodeState.refusesSigning, poison, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- A poisoned node emits no relay, partial, authority or handoff effect. -/
theorem poisonQuiet (cfg : Config) (s : NodeState) (env : StepEnv) (action : Action) (poison : s.poisoned = true) :
    (Node.step cfg s env action).effects = [] := by
  have run : action.channel = false → (Node.run cfg s (env.effective s) action).effects = [] := by
    intro direct
    cases action <;> simp only [Action.channel] at direct <;>
      simp only [Node.run, Node.runRelay, Transition.withoutEffects, Transition.mapEffects, List.map_eq_nil_iff]
    case ingressSpend token req =>
      split
      · rfl
      · unfold NodeState.ingressSpend NodeState.spendOwner NodeState.spendOwnerWith
        split
        · rfl
        · rw [admitNoncePoisoned cfg s _ _ poison]
          rfl
    case ingressRefresh req =>
      unfold NodeState.ingressRefresh
      rw [admitNoncePoisoned cfg s _ _ poison]
      rfl
    case rulingSpend token req phase =>
      have begin : (s.beginRuling cfg (env.effective s) token req).effects = [] := by
        unfold NodeState.beginRuling
        simp only [Id.run]
        split
        · rfl
        · rw [admitNoncePoisoned cfg s _ _ poison]
          rfl
      have finish : ∀ unwind, (s.endRuling cfg (env.effective s) token req unwind).effects = [] := by
        intro unwind
        unfold NodeState.endRuling NodeState.endRulingWith
        have refuses : s.refusesSigning = true := by simp [NodeState.refusesSigning, poison]
        cases unwind <;> simp only [Id.run, refuses, poison, Bool.not_true, Bool.and_false,
          Bool.false_and, Bool.not_false, Bool.and_self, ite_true] <;> (split <;> try rfl) <;> split <;> rfl
      cases phase
      · exact begin
      · exact finish false
      · exact finish true
    case authorizePartial member mode =>
      have poisoned : (s.retirementPass (env.effective s).preflight).poisoned = true := by
        unfold NodeState.retirementPass; split <;> exact poison
      cases found : Candidate.find (s.retirementPass (env.effective s).preflight) member with
      | none => simp [NodeState.authorize, found, Transition.refuse]; split <;> rfl
      | some c =>
        exact authorizeIneligible cfg _ _ c member mode found (by simp [Candidate.eligible, poisoned])
    case dispatchPartial id => simp [NodeState.dispatch, Transition.refuse, poison]
    case dispatchRelay nonce => simp [NodeState.dispatchRelay, Transition.refuse, poison]
    case handoffEffect id =>
      have poisoned : (s.retirementPass (env.effective s).preflight).poisoned = true := by
        unfold NodeState.retirementPass; split <;> exact poison
      simp [NodeState.handoff, Transition.refuse, poisoned]
    all_goals contradiction
  unfold Node.step Node.stepWith
  simp only [Node.commitLedger]
  cases channel : action.channel
  · repeat' split
    all_goals first | rfl | exact run channel
  · simp only [poison, Bool.and_self, ite_true]
    cases refused : action.linkRefused cfg.policy cfg.member.node env.link <;>
      cases framing : env.framing <;>
      simp only [StepEnv.effective, framing, refused, ite_true, Bool.false_eq_true, ite_false]
    all_goals repeat' split
    all_goals rfl

theorem law2 (cfg : Config) : Law2 cfg := by
  intro entry _
  obtain ⟨locked, poisoned, armed⟩ := nodeLatchesMonotone cfg entry.before entry.env entry.action
  refine ⟨locked, poisoned, fun previous => ⟨armed previous, ?_⟩, poisonQuiet cfg _ _ _⟩
  intro e emitted tx authority hot
  obtain ⟨c, _, eq, ready, _, _⟩ :=
    stepAuthorityHasOrigin cfg entry.before entry.env entry.action e tx emitted authority
  have armedNow : (entry.before.retirementPass (entry.env.effective entry.before).preflight).armed = true :=
    (retirementKeepsArm _ _).trans previous
  have role : c.role = .hot := by simpa [Candidate.role, eq] using hot
  rw [armStopsHot _ _ _ c role armedNow] at ready
  contradiction

theorem hotEffectsMature (cfg : Config) (entry : Attempt) (e : Effect) (tx : CheckedTx)
    (emitted : e ∈ (entry.result cfg).effects) (authority : tx ∈ e.authorizedMember) (hot : tx.txClass = .hot) :
    ∃ c : Candidate, c.checked = tx ∧ c.reservedAt ≤ entry.env.nowMono ∧
      cfg.policy.hold ≤ entry.env.nowMono - c.reservedAt := by
  obtain ⟨c, _, eq, allowed, _, _⟩ :=
    stepAuthorityHasOrigin cfg entry.before entry.env entry.action e tx emitted authority
  have role : c.role = .hot := by simpa [Candidate.role, eq] using hot
  exact ⟨c, eq, eligibleHotMature cfg _ (entry.env.effective entry.before) c role allowed⟩

theorem escapeFinalChecks (cfg : Config) (s : NodeState) (env : StepEnv)
    (c : Candidate) (ev : FinalEvidence) (kind : Handoff) (escape : c.role = .escape)
    (released : c.finalHandoff cfg s env ev = some kind) :
    cfg.policy.classify c.checked.tx = some .escape ∧ ev.exact.quorumOk cfg = true ∧
      s.escapeCoverageOk cfg c.checked env.preflight = true := by
  constructor
  · by_cases shape : cfg.policy.classify c.checked.tx = some .escape
    · exact shape
    · simp [Candidate.finalHandoff, escape, shape] at released
  constructor
  · cases quorum : ev.exact.quorumOk cfg
    · simp [Candidate.finalHandoff, escape, quorum] at released
    · rfl
  · exact escapeHandoffCoverage cfg s env c ev kind escape released

theorem quorumHasDistinctKeys (cfg : Config) (tx : Finalized) (valid : tx.quorumOk cfg = true) :
    tx.witnesses.length = tx.member.inputFacts.length ∧
    ∀ row ∈ tx.witnesses, (row.map Share.signer).Nodup ∧ row.length = cfg.policy.threshold := by
  simp [Finalized.quorumOk, List.all_eq_true] at valid
  refine ⟨valid.1.1, ?_⟩
  intro row member
  exact ⟨(valid.1.2 row member).2, (valid.1.2 row member).1⟩

theorem law4 (cfg : Config) : Law4 cfg := by
  intro entry _ e emitted tx escape
  cases e with
  | relay | authority | wirePartial => contradiction
  | handoff kind sent result =>
    cases role : sent.member.txClass <;> simp [Effect.escapeHandoff, role] at escape
    subst tx
    have member : sent.member ∈ (Effect.handoff kind sent result).authorizedMember := rfl
    obtain ⟨c, resident, exactMember, eligible, _, _, ev, permit, exactTx⟩ :=
      stepAuthorityHasOrigin cfg entry.before entry.env entry.action _ sent.member emitted member
    have escapeRole : c.role = .escape := by simpa [Candidate.role, exactMember] using role
    obtain ⟨dest, quorum, coverage⟩ := escapeFinalChecks _ _ _ c ev kind escapeRole permit
    rw [exactMember] at dest coverage
    rw [exactTx] at quorum
    exact ⟨⟨c, resident, exactMember, eligible, ev, exactTx, permit⟩, dest, coverage,
      quorum, quorumHasDistinctKeys cfg sent quorum⟩

end S25
