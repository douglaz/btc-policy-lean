prelude
import S25Proofs.Threshold

namespace S25

abbrev SigningMessage := UnsignedTx → InputFact → Nat → Digest

def Covers (sm : SigningMessage) (m : CheckedTx) (a : Authority) : Prop :=
  ∃ origin ∈ m.inputFacts.zipIdx, origin.2 = a.inputIdx ∧ sm m.tx origin.1 origin.2 = a.signingMessage

/-- A checked member reached authority through a Normal opening, or is not Hot. -/
def Origin (cfg : FederationConfig) (trace : List FederationAction) (node : NodeId) (m : CheckedTx) : Prop :=
  (∃ c, NormalOpening cfg trace node c ∧ c.checked = m) ∨
    ∃ role, cfg.policy.classify m.tx = some role ∧ role ≠ .hot

structure ThresholdInv (cfg : FederationConfig) (sm : SigningMessage) (trace : List FederationAction)
    (world : Federation) : Prop where
  sound : ∀ p ∈ world.states, ∀ c ∈ p.2.candidates, c.Sound cfg.policy sm
  opened : ∀ p ∈ world.states, ∀ c ∈ p.2.candidates, c.role = .hot → c.opened = true →
    p.2.armed = false → ∃ c0, NormalOpening cfg trace p.1 c0 ∧ c0.Same c
  exposed : ∀ a ∈ world.exposedAuthority, ∃ node, ∃ m : CheckedTx, Covers sm m a ∧ Origin cfg trace node m
  handed : ∀ sent ∈ world.handoffs, Origin cfg trace sent.1 sent.2.member

theorem runSnoc (cfg : FederationConfig) (trace : List FederationAction) (action : FederationAction) :
    Federation.run cfg (trace ++ [action]) = (Federation.run cfg trace).step cfg action := by
  simp [Federation.run, List.foldl_append]

theorem NormalOpening.lift {cfg : FederationConfig} {trace : List FederationAction} {node : NodeId}
    {c : Candidate} (opening : NormalOpening cfg trace node c) (action : FederationAction) :
    NormalOpening cfg (trace ++ [action]) node c := by
  obtain ⟨earlier, later, step, split, rest⟩ := opening
  exact ⟨earlier, later ++ [action], step, by simp [split], rest⟩

theorem Origin.lift {cfg : FederationConfig} {trace : List FederationAction} {node : NodeId}
    {m : CheckedTx} (origin : Origin cfg trace node m) (action : FederationAction) :
    Origin cfg (trace ++ [action]) node m :=
  origin.imp (fun ⟨c, opening, eq⟩ => ⟨c, opening.lift action, eq⟩) id

theorem lookupMem {world : Federation} {node : NodeId} {s : NodeState}
    (found : world.lookup node = some s) : (node, s) ∈ world.states := by
  unfold Federation.lookup at found
  cases chosen : world.states.find? (fun p => p.1 == node) with
  | none => simp [chosen] at found
  | some p =>
    simp only [chosen, Option.map_some, Option.some.injEq] at found
    have mem := List.mem_of_find?_eq_some chosen
    have key : p.1 = node := by simpa using List.find?_some chosen
    subst found
    rw [← key]
    exact mem

theorem collectStates (world : Federation) (node : NodeId) (r : StepResult) (p : NodeId × NodeState)
    (mem : p ∈ (world.collect node r).states) : p ∈ world.states ∨ p = (node, r.state) := by
  simp only [Federation.collect, List.mem_map] at mem
  obtain ⟨q, qMem, made⟩ := mem
  split at made
  · exact .inr made.symm
  · exact .inl (made ▸ qMem)

theorem collectLookup (world : Federation) (node : NodeId) (r : StepResult) (s : NodeState)
    (found : world.lookup node = some s) : (world.collect node r).lookup node = some r.state := by
  unfold Federation.lookup at found ⊢
  cases chosen : world.states.find? (fun p => p.1 == node) with
  | none => simp [chosen] at found
  | some p =>
    have key : p.1 = node := by simpa using List.find?_some chosen
    have same : world.states.find? ((fun p => p.1 == node) ∘
        (fun p => if p.1 == node then (node, r.state) else p)) = some p := by
      rw [← chosen]
      congr 1
      funext q
      simp only [Function.comp]
      split <;> simp_all
    simp only [Federation.collect]
    rw [List.find?_map, same]
    simp [key]

theorem foldAuthority (effects : List Effect) (log : List Authority) (a : Authority)
    (mem : a ∈ effects.foldl (fun log e => match e with
      | .authority row => Federation.addAuthority log row.authority
      | _ => log) log) :
    a ∈ log ∨ ∃ row, Effect.authority row ∈ effects ∧ a = row.authority := by
  induction effects generalizing log with
  | nil => exact .inl mem
  | cons e rest ih =>
    rcases ih _ mem with old | ⟨row, rowMem, eq⟩
    · cases e with
      | authority row =>
        simp only [Federation.addAuthority] at old
        split at old
        · exact .inl old
        · rcases List.mem_append.mp old with old | added
          · exact .inl old
          · exact .inr ⟨row, List.mem_cons_self .., by simpa using added⟩
      | relay | wirePartial | handoff => exact .inl old
    · exact .inr ⟨row, List.mem_cons_of_mem _ rowMem, eq⟩

theorem collectExposed (world : Federation) (node : NodeId) (r : StepResult) (a : Authority)
    (mem : a ∈ (world.collect node r).exposedAuthority) :
    a ∈ world.exposedAuthority ∨ ∃ row, Effect.authority row ∈ r.effects ∧ a = row.authority :=
  foldAuthority r.effects world.exposedAuthority a mem

theorem collectHanded (world : Federation) (node : NodeId) (r : StepResult) (sent : NodeId × Finalized)
    (mem : sent ∈ (world.collect node r).handoffs) :
    sent ∈ world.handoffs ∨ sent.1 = node ∧ ∃ kind outcome, Effect.handoff kind sent.2 outcome ∈ r.effects := by
  simp only [Federation.collect, List.mem_append, List.mem_filterMap] at mem
  rcases mem with old | ⟨e, eMem, made⟩
  · exact .inl old
  · cases e with
    | handoff kind tx outcome =>
      simp only [Option.some.injEq] at made
      subst made
      exact .inr ⟨rfl, kind, outcome, eMem⟩
    | relay | authority | wirePartial => simp at made

theorem eligibleHotOpen (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate)
    (eligible : c.eligible cfg s env = true) (hot : c.role = .hot) :
    c.opened = true ∧ s.armed = false := by
  cases opened : c.opened <;> cases armed : s.armed <;> simp_all [Candidate.eligible]

theorem ThresholdInv.lift {cfg : FederationConfig} {sm : SigningMessage} {trace : List FederationAction}
    {world : Federation} (inv : ThresholdInv cfg sm trace world) (action : FederationAction) :
    ThresholdInv cfg sm (trace ++ [action]) world where
  sound := inv.sound
  opened := fun p mem c cMem hot opened armed =>
    let ⟨c0, opening, same⟩ := inv.opened p mem c cMem hot opened armed
    ⟨c0, opening.lift action, same⟩
  exposed := fun a mem =>
    let ⟨node, m, covers, origin⟩ := inv.exposed a mem
    ⟨node, m, covers, origin.lift action⟩
  handed := fun sent mem => (inv.handed sent mem).lift action

theorem ThresholdInv.congr {cfg : FederationConfig} {sm : SigningMessage} {trace : List FederationAction}
    {world next : Federation} (inv : ThresholdInv cfg sm trace world) (states : next.states = world.states)
    (exposed : next.exposedAuthority = world.exposedAuthority) (handed : next.handoffs = world.handoffs) :
    ThresholdInv cfg sm trace next where
  sound := states ▸ inv.sound
  opened := states ▸ inv.opened
  exposed := exposed ▸ inv.exposed
  handed := handed ▸ inv.handed

theorem effectOrigin (cfg : FederationConfig) (sm : SigningMessage) (trace : List FederationAction)
    (world : Federation) (inv : ThresholdInv cfg sm trace world) (config : Config) (node : NodeId) (state : NodeState)
    (stateMem : (node, state) ∈ world.states) (env : StepEnv) (action : Action) (e : Effect) (m : CheckedTx)
    (emitted : e ∈ (Node.step config state env action).effects) (authority : m ∈ e.authorizedMember) :
    ∃ c ∈ state.candidates, c.checked = m ∧ Origin cfg trace node m ∧
      ∀ row, e = .authority row → row.share ∈ c.withheldShare := by
  obtain ⟨c, cMem, checked, eligible, _, detail⟩ :=
    stepAuthorityHasOrigin config state env action e m emitted authority
  refine ⟨c, cMem, checked, ?_, ?_⟩
  · cases role : c.role
    · obtain ⟨opened, armed⟩ := eligibleHotOpen config _ _ c eligible role
      rw [retirementKeepsArm] at armed
      obtain ⟨c0, opening, same⟩ := inv.opened _ stateMem c cMem role opened armed
      exact .inl ⟨c0, opening, same.2.trans checked⟩
    all_goals
      have classified := (inv.sound _ stateMem c cMem).1
      rw [role, checked] at classified
      exact .inr ⟨_, classified, by simp⟩
  · intro row eq
    subst eq
    exact detail

theorem collectInv (cfg : FederationConfig) (sm : SigningMessage) (trace : List FederationAction)
    (next : FederationAction) (world : Federation) (inv : ThresholdInv cfg sm trace world)
    (config : Config) (inNodes : config ∈ cfg.nodes) (smEq : config.crypto.signingMessage = sm)
    (node : NodeId) (state : NodeState) (env : StepEnv) (action : Action)
    (found : world.lookup node = some state)
    (before : (Federation.run cfg trace).lookup node = some state)
    (after : ((Federation.run cfg trace).step cfg next).lookup node =
      some (Node.step config state env action).state)
    (W : Federation)
    (states : W.states = (world.collect node (Node.step config state env action)).states)
    (exposed : W.exposedAuthority = (world.collect node (Node.step config state env action)).exposedAuthority)
    (handed : W.handoffs = (world.collect node (Node.step config state env action)).handoffs) :
    ThresholdInv cfg sm (trace ++ [next]) W := by
  have sealed := cfg.sealed config inNodes
  have cand := stepCand config state env action
  have stateMem := lookupMem found
  have lifted := inv.lift next
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p mem c cMem
    rw [states] at mem
    rcases collectStates world node _ p mem with old | rfl
    · exact inv.sound p old c cMem
    · rcases (cand c cMem).1 with ⟨prior, priorMem, same, shares⟩ | fresh
      · exact Candidate.soundOfSame same shares (inv.sound _ stateMem prior priorMem)
      · change c.Sound config.policy config.crypto.signingMessage at fresh
        rw [sealed, smEq] at fresh
        exact fresh
  · intro p mem c cMem hot opened armed
    rw [states] at mem
    rcases collectStates world node _ p mem with old | rfl
    · exact lifted.opened p old c cMem hot opened armed
    · by_cases prior : ∃ old ∈ state.candidates, old.Same c ∧ old.opened = true
      · obtain ⟨old, oldMem, same, oldOpen⟩ := prior
        have unarmed : state.armed = false := by
          cases was : state.armed
          · rfl
          · have := (nodeLatchesMonotone config state env action).2.2 was
            rw [this] at armed
            contradiction
        have oldHot : old.role = .hot := by simpa [Candidate.role, same.2] using hot
        obtain ⟨c0, opening, same0⟩ := inv.opened _ stateMem old oldMem oldHot oldOpen unarmed
        exact ⟨c0, opening.lift next, ⟨same0.1.trans same.1, same0.2.trans same.2⟩⟩
      · rcases (cand c cMem).2 hot opened with existing | ⟨armedNow | intent⟩
        · exact False.elim (prior existing)
        · rw [armed] at armedNow
          contradiction
        · refine ⟨c, ⟨trace, [], next, rfl, state, before, _, after, cMem, hot, opened, ?_, intent⟩, rfl, rfl⟩
          rintro ⟨old, oldMem, gen, checked, oldOpen⟩
          exact prior ⟨old, oldMem, ⟨gen, checked⟩, oldOpen⟩
  · intro a mem
    rw [exposed] at mem
    rcases collectExposed world node _ a mem with old | ⟨row, emitted, rfl⟩
    · exact lifted.exposed a old
    · obtain ⟨c, cMem, checked, origin, share⟩ :=
        effectOrigin cfg sm trace world inv config node state stateMem env action _ row.member emitted rfl
      obtain ⟨origin', originMem, index, message⟩ := (inv.sound _ stateMem c cMem).2 row.share (share row rfl)
      refine ⟨node, row.member, ⟨origin', checked ▸ originMem, index, ?_⟩, origin.lift next⟩
      rw [← checked]
      exact message
  · intro sent mem
    rw [handed] at mem
    rcases collectHanded world node _ sent mem with old | ⟨atNode, kind, outcome, emitted⟩
    · exact lifted.handed sent old
    · obtain ⟨_, _, _, origin, _⟩ :=
        effectOrigin cfg sm trace world inv config node state stateMem env action _ sent.2.member emitted rfl
      rw [atNode]
      exact origin.lift next

theorem applyNodeInv (cfg : FederationConfig) (sm : SigningMessage) (trace : List FederationAction)
    (next : FederationAction) (world : Federation) (inv : ThresholdInv cfg sm trace world)
    (sms : ∀ config ∈ cfg.nodes, config.crypto.signingMessage = sm)
    (node : NodeId) (env : StepEnv) (action : Action)
    (same : ∀ n, world.lookup n = (Federation.run cfg trace).lookup n)
    (stepped : (Federation.run cfg trace).step cfg next = world.applyNode cfg node env action) :
    ThresholdInv cfg sm (trace ++ [next]) (world.applyNode cfg node env action) := by
  unfold Federation.applyNode
  cases chosen : cfg.nodes.find? (fun c => c.member.node == node) with
  | none => exact inv.lift next
  | some config =>
    cases found : world.lookup node with
    | none => simpa [chosen, found] using inv.lift next
    | some state =>
      have inNodes := List.mem_of_find?_eq_some chosen
      simp only [Id.run]
      apply collectInv cfg sm trace next world inv config inNodes (sms config inNodes) node state env action
        found ((same node).symm.trans found)
      · rw [stepped]
        unfold Federation.applyNode
        simp only [chosen, found, Id.run]
        exact collectLookup world node _ state found
      all_goals rfl

theorem stepInv (cfg : FederationConfig) (sm : SigningMessage) (trace : List FederationAction)
    (next : FederationAction) (inv : ThresholdInv cfg sm trace (Federation.run cfg trace))
    (sms : ∀ config ∈ cfg.nodes, config.crypto.signingMessage = sm) :
    ThresholdInv cfg sm (trace ++ [next]) (Federation.run cfg (trace ++ [next])) := by
  rw [runSnoc]
  cases next with
  | attempt node env action =>
    exact applyNodeInv cfg sm trace _ _ inv sms node env action (fun _ => rfl) rfl
  | deliver index header token env =>
    simp only [Federation.step]
    split
    · exact inv.lift _
    · rename_i frame found
      let erased := { Federation.run cfg trace with
        inTransit := (Federation.run cfg trace).inTransit.eraseIdx index }
      exact applyNodeInv cfg sm trace _ erased (inv.congr rfl rfl rfl) sms _ env _ (fun _ => rfl)
        (by simp only [Federation.step, found]; rfl)
  | extract key =>
    simp only [Federation.step]
    split
    · exact inv.lift _
    · exact (inv.lift _).congr rfl rfl rfl

theorem thresholdInv (cfg : FederationConfig) (sm : SigningMessage)
    (sms : ∀ config ∈ cfg.nodes, config.crypto.signingMessage = sm) (trace : List FederationAction) :
    ThresholdInv cfg sm trace (Federation.run cfg trace) := by
  rw [← List.reverse_reverse trace]
  generalize trace.reverse = rev
  induction rev with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p mem c cMem
      obtain ⟨config, _, rfl⟩ := List.mem_map.mp mem
      simp [Node.initial] at cMem
    · intro p mem c cMem
      obtain ⟨config, _, rfl⟩ := List.mem_map.mp mem
      simp [Node.initial] at cMem
    · intro a mem
      simp [Federation.run, Federation.initial] at mem
    · intro sent mem
      simp [Federation.run, Federation.initial] at mem
  | cons next rest ih =>
    rw [List.reverse_cons]
    exact stepInv cfg sm rest.reverse next ih sms

theorem classifiedExternalIsHot (policy : Policy) (tx : UnsignedTx) (role : Role)
    (external : (policy.destinations tx).any (fun o => !policy.escape o) = true)
    (classified : policy.classify tx = some role) : role = .hot := by
  unfold Policy.classify at classified
  simp only at classified
  split at classified
  · rename_i empty
    rw [List.isEmpty_iff] at empty
    rw [empty] at external
    contradiction
  · split at classified
    · rename_i allEscape
      obtain ⟨o, oMem, notEscape⟩ := List.any_eq_true.mp external
      have := List.all_eq_true.mp allEscape o oMem
      simp [this] at notEscape
    · split at classified
      · cases classified
        rfl
      · contradiction

theorem law3 (cfg : FederationConfig) : Law3 cfg := by
  intro trace tx facts crypto world positive nonempty external sms injective uncovered
  have inv := thresholdInv cfg crypto.signingMessage sms trace
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, facts = first :: rest := by
    cases facts with
    | nil => contradiction
    | cons first rest => exact ⟨first, rest, rfl⟩
  have pair : (first, 0) ∈ (first :: rest).zipIdx := by simp [List.zipIdx_cons]
  refine ⟨?_, ?_⟩
  · intro reached
    obtain ⟨signers, nodup, enough, counted⟩ := reached (first, 0) pair
    by_cases exposure : ∃ signer ∈ signers,
        Authority.mk (crypto.signingMessage tx first 0) 0 signer ∈ world.exposedAuthority
    · obtain ⟨signer, _, mem⟩ := exposure
      obtain ⟨node, m, ⟨origin, originMem, index, message⟩, source⟩ := inv.exposed _ mem
      simp only at index message
      rcases source with ⟨c, opening, checked⟩ | ⟨role, classified, notHot⟩
      · subst checked
        exact uncovered ⟨node, c, opening, (first, 0), pair, origin, originMem, index, message⟩
      · rw [index] at message
        rw [injective _ _ _ _ _ message] at classified
        exact notHot (classifiedExternalIsHot cfg.policy tx role external classified)
    · have absent : ∀ signer ∈ signers,
          Authority.mk (crypto.signingMessage tx first 0) 0 signer ∉ world.exposedAuthority :=
        fun signer member exposed => exposure ⟨signer, member, exposed⟩
      have small := noThresholdWithoutMatchingHonestAuthority cfg trace _ 0 signers positive nodup absent counted
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le small enough)
  · rintro sent mem ⟨sameTx, sameFacts⟩
    rcases inv.handed sent mem with ⟨c, opening, checked⟩ | ⟨role, classified, notHot⟩
    · refine uncovered ⟨sent.1, c, opening, (first, 0), pair, (first, 0), ?_, rfl, ?_⟩
      · rw [checked, sameFacts]
        exact pair
      · rw [checked, sameTx]
    · rw [sameTx] at classified
      exact notHot (classifiedExternalIsHot cfg.policy tx role external classified)

end S25
