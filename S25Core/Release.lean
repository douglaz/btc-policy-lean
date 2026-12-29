prelude
import S25Core.Ingress
import S25Core.Escape

namespace S25

/-- The fee Bitcoin Core asks of `size` vbytes at a rate in sat/kvB: a fraction of a satoshi counts
as a whole one. -/
def relayFee (rate size : Nat) : Nat := (rate * size + 999) / 1000

/-- The fee evidence before the witness is complete: the sealed floor at the upper size bound, on every
node alike. The partial goes to the peers, so what this node can deliver by itself decides nothing here. -/
def CheckedTx.preWitnessFee (cfg : Config) (c : CheckedTx) (v : ChainView) : Bool :=
  v.packageChecked && c.fee ≥ cfg.policy.escapeFloor * c.sizeUpper

def Candidate.eligible (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate) (checkHold := true) : Bool :=
  c.opened && !s.poisoned &&
  match c.role with
  | .hot =>
    !s.lockedDown && !s.armed && !c.terminal && !c.wasBroadcast &&
      c.fireAt ≤ env.nowEff && max s.ratchet env.nowEff ≤ c.close cfg && (!checkHold || c.holdMature cfg env.nowMono)
  | .refresh =>
    !s.lockedDown && !c.terminal && !c.wasBroadcast && !s.subordinated env.nowEff &&
      c.fireAt ≤ env.nowEff && env.nowEff ≤ c.close cfg
  | .escape =>
    s.armed && (s.selectedSlot c).any SelectedSlot.duress &&
      s.overlayDeadline ≤ env.nowEff && env.nowEff ≤ s.overlayDeadline + cfg.policy.slack

def Candidate.ordinaryGround (s : NodeState) (c : Candidate) (v : ChainView) : Bool :=
  v.fresh && c.checked.inputFacts.all (fun fact => v.prevouts.any (fun coin => coin.fact == fact)) &&
    (v.unconfirmedClaims.isEmpty ||
      (c.role == .refresh && v.allowedReplacement.any (fun id =>
        s.retainedHistory.accepted.any (fun old => old.txid == id && old.txid != c.checked.txid &&
          old.txClass == .refresh && old.inputs == c.checked.inputs && old.fee < c.checked.fee))))

def Candidate.releaseEvidence (cfg : Config) (s : NodeState) (env : StepEnv) (c : Candidate) : Bool :=
  match c.role with
  | .escape =>
    env.preflight.preWitness == some ⟨c.gen, c.checked, env.preflight.stamp⟩ &&
      s.escapeCoverageOk cfg c.checked env.preflight && c.checked.preWitnessFee cfg env.preflight
  | .hot | .refresh => c.ordinaryGround s env.preflight

def Candidate.originalDeadline (cfg : Config) (s : NodeState) (c : Candidate) : Nat :=
  match c.role with
  | .escape => s.overlayDeadline + cfg.policy.slack
  | .hot | .refresh => c.close cfg

def EffectJournal.findRow (j : EffectJournal) (c : Candidate) (share : Share) : Option PartialRow :=
  j.rows.find? (fun row => row.gen == c.gen && row.member == c.checked && row.share == share)

def EffectJournal.queueFor (cfg : Config) (journal : EffectJournal) (now : Nat)
    (c : Candidate) (recipient : NodeId) (reservedRelayBytes : Nat) : Option EffectJournal := do
  if recipient == cfg.member.node || !cfg.policy.members.any (fun m => m.node == recipient) ||
      562 > 3 * ((cfg.policy.maxMessage - 511) / 4) then none
  else
    let rows := c.withheldShare.filterMap (journal.findRow c)
    let needed := rows.filter (fun row =>
      now ≤ row.originalDeadline &&
        !(journal.queue ++ journal.completedPartials).any (fun q => q.recipient == recipient && q.row == row))
    let queued := needed.zipIdx.map (fun (row, index) => ⟨journal.cursor + index + 1, recipient, row⟩)
    let next := { journal with queue := journal.queue ++ queued, cursor := journal.cursor + queued.length }
    if next.queueBytes + reservedRelayBytes > cfg.limits.outboxBytes then none else some next

def NodeState.hasProvenance (s : NodeState) (c : Candidate) : Bool :=
  s.retainedHistory.accepted.any (fun tx => decide (tx = c.checked))

def NodeState.commitPartialAuthority (cfg : Config) (s : NodeState) (env : StepEnv)
    (c : Candidate) (journal : EffectJournal) (new : List PartialRow) : Transition PartialRow :=
  Id.run do
  let firstEscape := c.role == .escape && !s.retainedHistory.cohorts.any (fun p => p.1 == c.id)
  let cohort := if firstEscape then s.selectedMaterials.map CheckedTx.commitId else []
  if firstEscape && !s.historyRoom cfg env.nowEff (HistoryFootprint.cohort cohort) then
    return .refuse s .storeCapacity
  let s := { s with effectJournal := journal }
  let s := if c.role == .hot then s.markExposed c.id else s
  let s := if firstEscape then
      { s with retainedHistory := { s.retainedHistory with
        cohorts := (c.id, cohort) :: s.retainedHistory.cohorts } }
    else s
  return ⟨s, .ok, new⟩

def NodeState.authorize (cfg : Config) (s : NodeState) (env : StepEnv)
    (member : Digest) (mode : PartialMode) : Transition PartialRow := Id.run do
  if s.effectJournal.integrityFault then return .refuse s .integrity
  let some c := Candidate.find s member | return .refuse s .unknownCandidate
  if !c.eligible cfg s env then return .refuse s .eligibility
  if !s.hasProvenance c then return .refuse s .integrity
  if !c.releaseEvidence cfg s env then return .refuse s .evidence
  let journal := s.effectJournal
  let deadline := c.originalDeadline cfg s
  let new := c.withheldShare.filterMap (fun share =>
    if (journal.findRow c share).isSome then none else some ⟨c.gen, c.checked, share, deadline, cfg.member.node⟩)
  if journal.rows.length + new.length > cfg.limits.historySlots * 24 * cfg.policy.members.length then
    return .refuse s .storeCapacity
  let rows := journal.rows ++ new
  let journal := { journal with rows }
  let queued := match mode with
    | .localWitness => some journal
    | .publicTransport recipient => journal.queueFor cfg env.nowEff c recipient s.reservedRelayBytes
  let some journal := queued | return .refuse s .queue
  return s.commitPartialAuthority cfg env c journal new

def PartialRow.message (r : PartialRow) : PartialMessage :=
  ⟨r.member.wallet, r.member.commitId, r.member.txid, r.member.userSigHash, true,
    r.share.inputIdx, r.sender, r.share.signature⟩

/-- A dispatch outcome changes queue residency, never the authorized row. -/
def NodeState.recordPartialDispatch (s : NodeState) (entry : QueueEntry) (outcome : Delivery) : NodeState :=
  let journal := s.effectJournal
  let attempts := journal.partialAttempts
  let count := ((attempts.find? (·.effectId == entry.id)).map (·.count)).getD 0
  { s with effectJournal := { journal with
      partialAttempts := ⟨entry.id, entry.row.gen, count + 1, outcome⟩ ::
        attempts.filter (·.effectId != entry.id)
      queue := if outcome == .retry then journal.queue else journal.queue.filter (·.id != entry.id)
      completedPartials := if outcome == .retry then journal.completedPartials
        else entry :: journal.completedPartials } }

def NodeState.dispatch (s : NodeState) (env : StepEnv) (effectId : Nat) : Transition PartialDelivery := Id.run do
  if s.poisoned || s.effectJournal.integrityFault then return .refuse s .integrity
  let j := s.effectJournal
  let some q := j.queue.find? (fun q => q.id == effectId) | return .refuse s .queue
  if env.nowEff > q.row.originalDeadline then
    return .refuse { s with effectJournal := { j with queue := j.queue.filter (fun q => q.id != effectId) } } .expiry
  if !j.rows.contains q.row then
    return .refuse { s with effectJournal := { j with integrityFault := true } } .integrity
  return ⟨s.recordPartialDispatch q env.transport, .ok, [⟨q.recipient, q.row.message, env.transport⟩]⟩

def NodeState.storePartial (cfg : Config) (s : NodeState) (env : StepEnv)
    (peer : NodeId) (msg : PartialMessage) : Transition Empty := Id.run do
  if msg.wallet != cfg.policy.wallet then return .refuse s .wallet
  if msg.signer != peer then return .refuse s .signer
  if !msg.sighashAll then return .refuse s .sighash
  let some c := Candidate.find s msg.member | return .refuse s .unknownCandidate
  if c.checked.expiry < env.nowEff && !s.delayedKeep c env.nowEff then
    return .refuse (s.evict c.id env.rawWall) .unknownCandidate
  if msg.txid != c.checked.txid then return .refuse s .txid
  if msg.userSigHash != c.checked.userSigHash then return .refuse s .witnessHash
  let some fact := (c.checked.inputFacts.drop msg.inputIdx).head? | return .refuse s .inputIndex
  let some sender := cfg.policy.members.find? (fun m => m.node == peer) | return .refuse s .channelAuth
  let message := cfg.crypto.signingMessage c.checked.tx fact msg.inputIdx
  if !cfg.crypto.verifyShare sender.signer message msg.signature then return .refuse s .partialSignature
  let share : Share := ⟨msg.inputIdx, message, sender.signer, msg.signature⟩
  let same := fun (p : Share) => p.inputIdx == share.inputIdx && p.signer == share.signer
  if c.partials.any same then return ⟨s, .ok, []⟩
  return ⟨s.updateCandidate c.id (fun resident =>
    if resident.gen == c.gen then { resident with partials := resident.partials ++ [share] }
    else resident), .ok, []⟩

def NodeState.finalize (cfg : Config) (s : NodeState) (c : Candidate) : Option Finalized := do
  let localShares := (s.effectJournal.rows.filter (fun r => r.gen == c.gen && r.member == c.checked)).map PartialRow.share
  let shares := c.partials ++ localShares
  let rows ← c.checked.inputFacts.zipIdx.mapM (fun (fact, idx) =>
    let msg := cfg.crypto.signingMessage c.checked.tx fact idx
    let eligible := cfg.policy.members.filterMap (fun m =>
      shares.find? (fun share => share.inputIdx == idx && share.signer == m.signer &&
        share.signingMessage == msg && cfg.crypto.verifyShare m.signer msg share.signature))
    if eligible.length ≥ cfg.policy.threshold then some (eligible.take cfg.policy.threshold) else none)
  return ⟨c.checked, c.checked.userSigs, rows⟩

def FinalEvidence.checks (f : FinalEvidence) (v : ChainView) (exact : Finalized) : Bool :=
  v.fresh && v.packageChecked && f.view == v.stamp && decide (f.exact = exact) && f.verifiedWitness &&
    decide (exact.userWitnesses = exact.member.userSigs) &&
    exact.member.sizeLower ≤ f.size && f.size ≤ exact.member.sizeUpper

def Finalized.quorumOk (cfg : Config) (tx : Finalized) : Bool :=
  decide (tx.witnesses.length = tx.member.inputFacts.length) &&
    tx.witnesses.all (fun row =>
      decide (row.length = cfg.policy.threshold ∧ (row.map Share.signer).Nodup)) &&
    ((tx.member.inputFacts.zip tx.witnesses).zipIdx).all (fun ((fact, row), inputIdx) =>
      let message := cfg.crypto.signingMessage tx.member.tx fact inputIdx
      let descriptorOrder := cfg.policy.members.filterMap (fun member =>
        row.find? (fun share => share.signer == member.signer))
      row == descriptorOrder && row.all (fun share =>
        share.inputIdx == inputIdx && share.signingMessage == message &&
          cfg.crypto.verifyShare share.signer message share.signature))

/-- Strictly past the local delivery horizon: before it the node contacts no escape operator. -/
def NodeState.pastHorizon (cfg : Config) (s : NodeState) (nowEff : Nat) : Bool :=
  nowEff > s.overlayDeadline + cfg.policy.deliveryHorizon

/-- The session's proof names the provisioned recipient and this parent, on the provisioned link. -/
def OperatorSession.bound (session : OperatorSession) (operator : EscapeOperator) (parent : Digest) : Bool :=
  session.recipient == operator.recipient && session.parent == parent && decide (session.link = operator.link)

/-- For an Escape the backend's own acceptance decides the broadcast, whatever the signed fee is. An
export needs both its refusal for the fee and a signed fee below the requirement at the exact size;
where the two disagree the pass delivers nothing. -/
def Candidate.finalHandoff (cfg : Config) (s : NodeState) (env : StepEnv)
    (c : Candidate) (final : FinalEvidence) : Option Handoff :=
  let v := env.preflight
  match c.role with
  | .hot | .refresh =>
    if final.standaloneAccepted && c.ordinaryGround s v then some .broadcast else none
  | .escape => do
    if !(decide (cfg.policy.classify c.checked.tx = some .escape)) || !final.exact.quorumOk cfg ||
        !s.escapeCoverageOk cfg c.checked v || c.checked.fee < cfg.policy.escapeFloor * final.size then none
    else if final.standaloneAccepted then some .broadcast
    else
      let session ← v.operator
      let operator ← cfg.policy.escapeOperator
      if final.belowFloor && final.spendableEscapeOutput &&
          v.preWitness == some ⟨c.gen, c.checked, v.stamp⟩ && v.packageChecked &&
          v.standaloneRate.any (fun rate => c.checked.fee < relayFee rate final.size) &&
          session.wallet == cfg.policy.wallet && session.authenticated && session.authorized &&
          session.bound operator c.checked.txid && s.pastHorizon cfg env.nowEff then
        some (.exportParent session.recipient)
      else none

/-- A proposal still matters only while its handoff awaits a backend answer for a
    resident generation. A new proposal retires the rest with their records, so
    retries never exhaust the journal. -/
def EffectJournal.awaitingAnswer (j : EffectJournal) (candidates : List Candidate) (p : Proposal) : Bool :=
  j.handoffs.any (·.1 == p.id) && !j.results.any (·.1 == p.id) &&
    candidates.any (fun c => c.gen == p.gen && c.checked == p.evidence.exact.member)

def NodeState.propose (cfg : Config) (s : NodeState) (env : StepEnv) (member : Digest) : Transition Empty := Id.run do
  let some c := Candidate.find s member | return .refuse s .unknownCandidate
  if !c.eligible cfg s env (checkHold := false) then return .refuse s .eligibility
  let some exact := s.finalize cfg c | return .refuse s .quorum
  let some evidence := env.preflight.finalEvidence | return .refuse s .evidence
  if !evidence.checks env.preflight exact || (c.finalHandoff cfg s env evidence).isNone then
    return .refuse s .evidence
  let j := s.effectJournal
  let live := j.proposals.filter (j.awaitingAnswer s.candidates)
  if live.length ≥ cfg.limits.historySlots then return .refuse s .storeCapacity
  let id := j.cursor + 1
  let row : Proposal := ⟨id, c.gen, evidence⟩
  let handoffs := j.handoffs.filter (fun h => live.any (·.id == h.1))
  let results := j.results.filter (fun r => live.any (·.id == r.1))
  let settlements := (live.filter (fun p => j.settlements.contains p.id)).map Proposal.id
  let journal := { j with cursor := id, proposals := live ++ [row], handoffs, results, settlements }
  return ⟨{ s with effectJournal := journal },
    .ok, []⟩

def EffectJournal.setResult (j : EffectJournal) (id : Nat) (answer : Option BackendResult) : EffectJournal :=
  { j with results := j.results.filter (·.1 != id) ++ (answer.map (id, ·)).toList }

/-- While a handoff waits for an answer it has no result row. A completed transport
    can record `.unknown` separately so the next proposal can retire the attempt. -/
def EffectJournal.beginHandoff (j : EffectJournal) (id : Nat) (kind : Handoff)
    (result : BackendResult) : EffectJournal :=
  let j : EffectJournal := { j with handoffs := j.handoffs.filter (·.1 != id) ++ [(id, kind)] }
  j.setResult id (if result == .unknown then none else some result)

def NodeState.handoff (cfg : Config) (s : NodeState) (env : StepEnv) (effectId : Nat) : Transition BackendHandoff := Id.run do
  let j := s.effectJournal
  if s.poisoned || j.integrityFault then return .refuse s .integrity
  let some proposal := j.proposals.find? (fun p => p.id == effectId) | return .refuse s .queue
  let member := proposal.evidence.exact.member
  let some c := Candidate.find s member.commitId | return .refuse s .unknownCandidate
  if c.gen != proposal.gen || !(decide (c.checked = member)) || !c.eligible cfg s env then
    return .refuse s .eligibility
  if !s.hasProvenance c then return .refuse s .integrity
  let some evidence := env.preflight.finalEvidence | return .refuse s .evidence
  if !evidence.checks env.preflight proposal.evidence.exact then return .refuse s .evidence
  let some kind := c.finalHandoff cfg s env evidence | return .refuse s .evidence
  let result := env.preflight.result
  let s := { s with effectJournal := j.beginHandoff effectId kind result }
  let s := if c.role == .hot then s.markExposed c.id else s
  let s := if c.role != .escape && result == .broadcast then
      s.updateCandidate c.id (fun c => { c with wasBroadcast := true })
    else s
  return ⟨s, .ok, [⟨kind, evidence.exact, result⟩]⟩

/-- The backend answer to an earlier handoff under the same effect id. Only a
    successful broadcast of the exact ordinary member marks it broadcast. The
    answer never changes exposure, authority or history. -/
def NodeState.recordBackendResult (s : NodeState) (effectId : Nat) (result : BackendResult) : NodeState := Id.run do
  let j := s.effectJournal
  let some proposal := j.proposals.find? (fun p => p.id == effectId) | return s
  if !j.handoffs.any (fun h => h.1 == effectId) then return s
  let s := { s with effectJournal := j.setResult effectId (some result) }
  let member := proposal.evidence.exact.member
  let some c := Candidate.find s member.commitId | return s
  if c.role != .escape && result == .broadcast && c.gen == proposal.gen && decide (c.checked = member) then
    return s.updateCandidate c.id (fun c => { c with wasBroadcast := true })
  return s

end S25
