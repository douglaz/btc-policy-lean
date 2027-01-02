prelude
import S25Core.Lifecycle
import S25Core.Public

namespace S25

def Request.wireLength (r : Request) : Nat := 511 + 4 * ((r.padLength + 2) / 3)

def Request.fits (cfg : Config) (r : Request) : Bool :=
  r.padLength ≤ 3 * ((cfg.policy.maxMessage - 511) / 4)

def NodeState.peerIds (cfg : Config) : List NodeId :=
  (cfg.policy.members.map Member.node).filter (· != cfg.member.node)

def NodeState.relayCost (cfg : Config) (r : Request) : Nat :=
  r.padLength + 128 * (NodeState.peerIds cfg).length

def NodeState.canRelay (cfg : Config) (s : NodeState) (r : Request) : Bool :=
  s.effectJournal.queueBytes + s.reservedRelayBytes + NodeState.relayCost cfg r ≤ cfg.limits.relayBytes

def NodeState.relay (cfg : Config) (s : NodeState) (r : Request) (reply : Reply) : Transition RelayDelivery :=
  ⟨s, reply, (NodeState.peerIds cfg).map (fun peer => ⟨peer, r, r.wireLength⟩)⟩

/-- The first handoff lets the intent count holders. The row keeps its outbox
    space for re-sends to busy peers until its release or expiry. -/
def NodeState.markRelayed (s : NodeState) (row : RelayReservation) : NodeState :=
  if s.effectJournal.relays.contains row then
    { s with intents := s.intents.map fun i =>
        if i.nonceKey == row.nonce && i.expiryWall == row.deadline && !i.ruling && !i.retired then
          { i with relayReady := true }
        else i }
  else s

abbrev NodeState.releaseRelay (s : NodeState) (row : RelayReservation) (handedOff : Bool) : NodeState :=
  let journal := s.effectJournal
  let intents := if handedOff && journal.relays.contains row then
    s.intents.map fun i =>
      if i.nonceKey == row.nonce && i.expiryWall == row.deadline && !i.ruling && !i.retired then
        { i with relayReady := true }
      else i
    else s.intents
  { s with intents, effectJournal := { journal with relays := journal.relays.filter (· != row) } }

def NodeState.dispatchRelay (s : NodeState) (env : StepEnv) (nonce : Nonce) :
    Transition RelayDelivery :=
  if s.poisoned || s.effectJournal.integrityFault then .refuse s .integrity else
    let journal := s.effectJournal
    match journal.relays.find? (fun r => r.nonce == nonce) with
    | none => .refuse s .queue
    | some row =>
      if env.nowEff > row.deadline then .refuse (s.releaseRelay row false) .expiry else
        let next := if env.transport == .retry then s else s.releaseRelay row (env.transport == .sent)
        ⟨next, .ok, row.recipients.map (fun recipient => ⟨recipient, row.request, row.wireBytes⟩)⟩

def NodeState.retainFailedRelay (s : NodeState) (env : StepEnv) (effects : List Effect) :
    NodeState :=
  if env.transport != .retry then s else
    let sends := effects.filterMap (fun e => match e with
      | .relay peer req length => some (peer, req, length)
      | _ => none)
    match sends.head? with
    | none => s
    | some (_, req, length) =>
      let journal := s.effectJournal
      if journal.relays.any (fun r => r.nonce == req.auth.nonce && r.deadline == req.auth.expiry) then s
      else
        let row : RelayReservation :=
          ⟨req.auth.nonce, req, sends.map Prod.fst, length, req.auth.expiry⟩
        { s with effectJournal := { journal with relays := row :: journal.relays } }

def expiryGate (cfg : Config) (env : StepEnv) (expiry : Nat) : Option Refusal :=
  if expiry ≤ env.nowEff || expiry > env.rawWall + cfg.policy.maxAge || expiry > maxU64 then some .expiry
  else none

def spendClockGate (cfg : Config) (env : StepEnv) (expiry : Nat) : Option Refusal :=
  (expiryGate cfg env expiry).or (if expiry < env.nowEff + cfg.policy.deliveryHorizon then some .horizon else none)

/-- Gate 13: the decision of the commit hold where there was one. The high water can have risen since then, and
gate 16 reads it as it stands. -/
def StepEnv.commitGate (env : StepEnv) (cfg : Config) (s : NodeState) (expiry : Nat) : Option Refusal :=
  env.committed.getD (spendClockGate cfg (env.effective s) expiry)

def NonceRecord.live (n : NonceRecord) (env : StepEnv) : Bool :=
  n.owner.isSome || n.expiry > env.nowEff || n.monoDeadline.any (env.nowMono < ·)

def NodeState.admitNonce (cfg : Config) (s : NodeState) (env : StepEnv) (r : Request) :
    Except Refusal (NodeState × NonceRecord) := do
  let a := r.auth
  if s.refusesSigning then throw .lockdown
  if !cfg.crypto.checkCoordinator cfg.policy.wallet r then throw .coordinator
  if a.revision != 5 then throw .protocolVersion
  if a.policyVersion != cfg.policy.policyVersion then throw .version
  if a.nonce.isEmpty || a.nonce.length > 64 then throw .nonceShape
  if let some reason := expiryGate cfg env a.expiry then throw reason
  let live := fun (n : NonceRecord) => n.live env
  let keep := s.nonceLog.filter live
  if keep.any (fun n => n.key == a.nonce) then throw .nonceReplay
  if keep.length ≥ cfg.limits.nonceSlots then throw .nonceCapacity
  let mono := match r with
    | .spend _ => some (env.nowMono + (a.expiry - env.nowEff))
    | .refresh _ => none
  if mono.any (maxU64 < ·) then throw .expiry
  let reclaimed := s.nonceLog.filter (fun n => !live n)
  let water := reclaimed.foldl (fun w n => max w n.expiry) s.coordHighWater
  let intents := s.intents.filter (fun i => !reclaimed.any (fun n => n.key == i.nonceKey))
  let n : NonceRecord := { key := a.nonce, expiry := a.expiry, monoDeadline := mono }
  return ({ s with nonceLog := n :: keep, intents, coordHighWater := water }, n)

def SpendRequest.replayKey (r : SpendRequest) : ReplayKey :=
  ⟨r.hot, some r.escape, r.auth.expiry⟩

def RefreshRequest.replayKey (r : RefreshRequest) : ReplayKey :=
  ⟨r.refresh, none, r.auth.expiry⟩

def NodeState.acceptedReplay (s : NodeState) (key : ReplayKey) : Option ReplayRecord :=
  s.replayKeys.find? (fun entry => entry.key == key && match entry.reply with
    | .accepted .. => true
    | _ => false)

def NodeState.cachedRefusal (s : NodeState) (key : ReplayKey) : Option ReplayRecord :=
  s.replayKeys.find? (fun entry =>
    entry.key.principal == key.principal && entry.key.expiry == key.expiry &&
      match entry.reply with | .decodedRefusal _ => true | _ => false)

def NodeState.addReplay (s : NodeState) (key : ReplayKey) (pair : Option (Digest × Digest))
    (reply : Reply) : NodeState :=
  { s with replayKeys := ⟨key, pair, reply⟩ :: s.replayKeys }

def SpendRequest.cacheableRefusal (req : SpendRequest) (cfg : Config) : Refusal → Bool
  | .txShape | .unknownInput | .destination | .fee => req.hot.userSigOk cfg
  | _ => false

def HistoryFootprint.fits (f : HistoryFootprint) (limits : Limits) : Bool :=
  f.records ≤ limits.historySlots && f.bytes ≤ limits.historyBytes &&
    f.references ≤ limits.historyReferences && f.variants ≤ limits.historyVariants &&
    f.edges ≤ limits.historyEdges && f.selections ≤ limits.historySelections

/-- The highest reported share of any of the five accounting ceilings (API-19). -/
def HistoryFootprint.level (f : HistoryFootprint) (limits : Limits) : Nat :=
  let reaches := fun p =>
    let used := fun charge ceiling => ceiling > 0 && p * ceiling ≤ 100 * charge
    used f.records limits.historySlots || used f.bytes limits.historyBytes ||
    used f.references limits.historyReferences || used f.variants limits.historyVariants ||
    used f.edges limits.historyEdges
  if reaches 95 then 95 else if reaches 80 then 80 else if reaches 50 then 50 else 0

def ReplayKey.material (key : ReplayKey) : List RawMember :=
  key.principal :: key.escape.toList

/-- The index reserves exact PSBT lengths and binding references. Fixed space
    covers context, pair ids, the reply and its bounded fault list. -/
def ReplayKey.indexFootprint (key : ReplayKey) : HistoryFootprint :=
  let members := key.material
  { bytes := 512 + (members.map (fun m => 8 + m.bytes.size)).sum,
    references := members.length }

def HistoryFootprint.selection : HistoryFootprint :=
  { selections := 1, bytes := 2 * 32 + 8 + 1, references := 2 }

/-- An evaluation pays for retained material and slots for later exact
    exposure, lineage and Escape retirement. -/
def ReplayKey.retainedFootprint (key : ReplayKey) (peers : Nat) : HistoryFootprint :=
  let members := key.material
  let base := { records := 1, bytes := 8 : HistoryFootprint }
  let base := if key.escape.isSome then base.add HistoryFootprint.selection else base
  members.foldl (fun acc m =>
    let inputs := max m.tx.inputs.length m.facts.length
    let scripts := (m.tx.outputs.map (fun o => 12 + o.script.length)).sum +
      (m.facts.map (fun f => 52 + f.script.length + f.witnessScript.length)).sum
    let witnesses := (m.userSigs.map (fun sig => 4 + sig.length)).sum
    let bytes := 512 + m.bytes.size + scripts + witnesses + inputs * (128 + 192 * peers)
    acc.add { records := 1, variants := 1, edges := inputs, references := inputs, bytes }) base

def HistoryFootprint.cohort (members : List Digest) : HistoryFootprint :=
  { bytes := 36 + 32 * members.length, references := members.length }

def NodeState.historyRoom (cfg : Config) (s : NodeState) (now : Nat) (cost : HistoryFootprint) : Bool :=
  let retained := s.retainedHistory.evaluated.foldl
    (fun acc key => acc.add (key.retainedFootprint cfg.policy.members.length)) cost
  let replay := s.replayKeys.foldl
    (fun acc row => if row.live now then acc.add row.key.indexFootprint else acc) retained
  let total := s.retainedHistory.cohorts.foldl
    (fun acc row => acc.add (HistoryFootprint.cohort row.2)) replay
  total.fits cfg.limits

def NodeState.evaluationFootprint (cfg : Config) (s : NodeState) (key : ReplayKey) : HistoryFootprint :=
  if s.retainedHistory.evaluated.contains key then key.indexFootprint
  else key.indexFootprint.add (key.retainedFootprint cfg.policy.members.length)

def RetainedHistory.charge (h : RetainedHistory) (key : ReplayKey) (peers : Nat) : RetainedHistory :=
  { h with evaluated := key :: h.evaluated, charged := (key.retainedFootprint peers).add h.charged }

def NodeState.evaluated (s : NodeState) (key : ReplayKey) (peers : Nat) : NodeState :=
  if s.retainedHistory.evaluated.contains key then s
  else { s with retainedHistory := s.retainedHistory.charge key peers }

def NodeState.reserveSlot (s : NodeState) (hot escape : Digest) : NodeState :=
  if s.selectedSlots.any (fun slot => slot.escapeId == escape) then s else
    { s with selectedSlots := ⟨escape, hot, false, 0⟩ :: s.selectedSlots }

def NodeState.publishSpend (cfg : Config) (s : NodeState) (req : SpendRequest) (i : HolderIntent)
    (reply : Reply) (stageIntent : Bool) (propagate : Bool) : Transition RelayDelivery :=
  let s := s.putIntent (if stageIntent then { i with ruling := false } else i.retire)
  if propagate then s.relay cfg (.spend req) reply else ⟨s, reply, []⟩

def NodeState.signed (cfg : Config) (c : CheckedTx) : Option (List Share) :=
  c.inputFacts.zipIdx.mapM (fun (fact, idx) => do
    let message := cfg.crypto.signingMessage c.tx fact idx
    let sig ← cfg.crypto.signShare cfg.member.signer message
    if cfg.crypto.verifyShare cfg.member.signer message sig then
      some ⟨idx, message, cfg.member.signer, sig⟩
    else none)

def Candidate.compatible (c : Candidate) (m : CheckedTx) (other : Option Digest) : Bool :=
  c.checked.commitId == m.commitId && c.checked.tx == m.tx && c.checked.txClass == m.txClass &&
    c.checked.expiry == m.expiry && c.checked.inputFacts == m.inputFacts &&
    c.checked.wallet == m.wallet && c.checked.policyVersion == m.policyVersion && c.pairSibling == other

def NodeState.remainingCharges (cfg : Config) (s : NodeState) (env : StepEnv) : List Reservation :=
  s.hotLedger.filter (fun r =>
    !(env.nowMono - r.reservedAt > cfg.policy.hotWindow && env.rawWall > r.expiry))

def NodeState.candidateRoom (cfg : Config) (s : NodeState) (members : List CheckedTx) : Bool :=
  s.candidates.length + members.length ≤ cfg.limits.candidates &&
    ((s.candidates.map Candidate.checked ++ members).map CheckedTx.retainedBytes).sum ≤ cfg.limits.candidateBytes

def NodeState.retainMembers (s : NodeState) (members : List CheckedTx) : NodeState :=
  { s with retainedHistory := { s.retainedHistory with
      accepted := members.foldl (fun acc m => if acc.contains m then acc else m :: acc)
        s.retainedHistory.accepted } }

def NodeState.registerSpend (cfg : Config) (s : NodeState) (env : StepEnv)
    (req : SpendRequest) (i : HolderIntent) (hot escape : CheckedTx)
    (charges : List Reservation) : Transition RelayDelivery := Id.run do
  let hotId := hot.commitId
  let escapeId := escape.commitId
  let resident := s.pair hotId escapeId
  let compatible := resident.any (fun (h, e) =>
    h.compatible hot (some escapeId) && e.compatible escape (some hotId))
  let fireAt := if compatible then (resident.map (·.1.fireAt)).getD 0 else env.nowEff + cfg.policy.hold
  if hot.expiry < fireAt + cfg.policy.slack then
    return (s.reserveSlot hotId escapeId).publishSpend cfg req i (.refused .schedule) true true
  let some hotShares := NodeState.signed cfg hot |
    return s.publishSpend cfg req i (.refused .signing) false false
  let some escapeShares := NodeState.signed cfg escape |
    return s.publishSpend cfg req i (.refused .signing true) false false
  let acceptedIntent := { i with localAccepted := true }
  if compatible then
    let record := s.replayKeys.find? (fun r => r.pair == some (hotId, escapeId) &&
      match r.reply with | .accepted .. => true | _ => false)
    let reply := (record.map ReplayRecord.reply).getD (.accepted hotId (some escapeId) fireAt i.firstSeen)
    let next := (s.addReplay req.replayKey (some (hotId, escapeId)) reply).acceptanceSchedule
      cfg env.nowEff (resident.map Prod.fst)
    return next.publishSpend cfg req acceptedIntent reply true true
  if hotId == escapeId || (Candidate.find s hotId).isSome || (Candidate.find s escapeId).isSome then
    return (s.reserveSlot hotId escapeId).publishSpend cfg req i (.refused .identity) true true
  if s.retainedHistory.accepted.any (fun old => old.txClass == .hot && old.commitId == hotId) then
    return s.publishSpend cfg req i (.refused .identity) true true
  if !s.candidateRoom cfg [hot, escape] then
    return (s.reserveSlot hotId escapeId).publishSpend cfg req i (.refused .candidateCapacity) true true
  if s.pendingLog.length ≥ cfg.limits.pendingSlots then
    return s.publishSpend cfg req i (.refused .storeCapacity) true true
  let h : Candidate := ⟨s.generation + 1, hot, some escapeId, false, fireAt,
    env.nowMono, hotShares, [], false, false⟩
  let e : Candidate := ⟨s.generation + 2, escape, some hotId, false, fireAt,
    env.nowMono, escapeShares, [], false, false⟩
  let hold : PendingEntry := ⟨hotId, hot.txid, escapeId, escape.txid, hot.inputs, hot.expiry⟩
  let reservation : Reservation := ⟨hotId, hot.hotCharge, hot.expiry, env.nowMono, false⟩
  let new := if charges.any (fun r => r.member == hotId) then charges else reservation :: charges
  let some ledger := HotLedger.check cfg.policy.hotMaxWindow new |
    return s.publishSpend cfg req i (.refused .hotVelocity) true true
  let reply := Reply.accepted hotId (some escapeId) fireAt i.firstSeen
  let next := { s with
    candidates := h :: e :: s.candidates
    ledger
    pendingLog := hold :: s.pendingLog
    generation := s.generation + 2 }
  let next := ((next.retainMembers [hot, escape]).reserveSlot hotId escapeId).addReplay
    req.replayKey (some (hotId, escapeId)) reply
  return (next.acceptanceSchedule cfg env.nowEff (some h)).publishSpend cfg req acceptedIntent reply true true

def NodeState.freshSpend (cfg : Config) (s : NodeState) (env : StepEnv)
    (req : SpendRequest) (i : HolderIntent) : Transition RelayDelivery := Id.run do
  let hotId := req.hot.identity cfg req.auth.expiry
  let escapeId := req.escape.identity cfg req.auth.expiry
  let i := { i with spendCommitId := some hotId, boundPair := some (hotId, escapeId) }
  let room := fun () => s.historyRoom cfg env.nowEff (s.evaluationFootprint cfg req.replayKey)
  if let some cached := s.cachedRefusal req.replayKey then
    if cached.key.escape == some req.escape then
      return s.publishSpend cfg req i cached.reply false false
    if s.retainedHistory.evaluated.contains req.replayKey then
      return s.publishSpend cfg req i cached.reply false false
    if !room () then
      return s.publishSpend cfg req i (.refused .storeCapacity) true true
    return s.publishSpend cfg req i cached.reply false false
  if !room () then
    return s.publishSpend cfg req i (.refused .storeCapacity) true true
  if !env.preflight.fresh then
    return s.publishSpend cfg req i (.refused .preflight) true true
  let s := s.prune cfg env
  let s := if req.hot.userSigOk cfg then s.evaluated req.replayKey cfg.policy.members.length else s
  match checkedMember cfg req.auth.expiry .hot req.hot env.preflight.prevouts env.preflight.unconfirmedClaims with
  | .error .hotBudget =>
    return (s.reserveSlot hotId escapeId).publishSpend cfg req i (.refused .hotBudget) true true
  | .error reason =>
    if req.cacheableRefusal cfg reason then
      let faults := req.hot.faults cfg.policy env.preflight .spend reason
      let reply := Reply.decodedRefusal (reason.signView false faults)
      return (s.addReplay req.replayKey i.boundPair reply).publishSpend cfg req i reply false false
    return s.publishSpend cfg req i (.refused reason) false false
  | .ok hot =>
    let charges := s.remainingCharges cfg env
    let cost := if charges.any (fun r => r.member == hotId) then 0 else hot.hotCharge
    if (charges.map Reservation.charge).sum + cost > cfg.policy.hotMaxWindow ||
        (cost > 0 && charges.length ≥ cfg.limits.ledgerSlots) then
      return (s.reserveSlot hotId escapeId).publishSpend cfg req i (.refused .hotVelocity) true true
    match checkedMember cfg req.auth.expiry .escape req.escape env.preflight.prevouts env.preflight.unconfirmedClaims with
    | .error reason => return s.publishSpend cfg req i (.refused reason true) false false
    | .ok escape =>
      if !hot.sameCoins escape then return s.publishSpend cfg req i (.refused .txShape true) false false
      return s.registerSpend cfg env req i hot escape charges

def StepEnv.registrationSample (env : StepEnv) (s : NodeState) : StepEnv :=
  match env.registration with
  | none => env.effective s
  | some clocks =>
    let sample := { env with
      rawWall := clocks.rawWall
      nowMono := clocks.nowMono
      chanHighWater := clocks.chanHighWater }
    sample.effective s

def NodeState.spendIntent (cfg : Config) (env : StepEnv)
    (req : SpendRequest) (nonce : NonceRecord) (pin : PinVerdict) : HolderIntent :=
  {
    nonceKey := nonce.key, carrierHash := cfg.crypto.carrierHash req,
    spendCommitId := none, boundPair := none,
    localAccepted := false, localDuress := pin == .duress,
    firstSeen := env.nowEff, expiryWall := nonce.expiry, deadlineMono := nonce.monoDeadline.getD 0,
    holders := [cfg.member.node]
    signatureTag := cfg.crypto.signatureTag req.auth.coordSig
    relayReady := env.transport == .sent
  }

/-- Gate 12's lookup, under the commit hold: a pair another request had accepted or refused while this
one's PIN was being checked is bound too. It reads what gates 19 and 20 read: the record of this very pair,
or a refusal of this Spend when the history has evaluated the pair. It does not read the clock: a record has
the request's own expiry, which gate 13 decides again. -/
def NodeState.bindIntent (cfg : Config) (s : NodeState) (req : SpendRequest) (i : HolderIntent) : HolderIntent :=
  let key := req.replayKey
  let binding :=
    if (s.cachedRefusal key).isSome && s.retainedHistory.evaluated.contains key then
      some (req.hot.identity cfg req.auth.expiry, req.escape.identity cfg req.auth.expiry)
    else (s.replayKeys.find? (fun r => r.key == key)).bind ReplayRecord.pair
  { i with spendCommitId := binding.map Prod.fst, boundPair := binding }

def NodeState.rulingOwned (s : NodeState) (token : SpendToken) (req : SpendRequest) : Bool :=
  s.nonceLog.any (fun n => n.owner == some token && n.key == req.auth.nonce && n.expiry == req.auth.expiry)

/-- The request with the members the node already holds for the same wire bytes and expiry. Gate 12 looks a
pair up before its members are decoded, and a request refused at gates 13 to 15 never decodes them. The
records the lookup reads are of evaluated pairs, so a pair not found here has no binding. -/
def NodeState.recorded (s : NodeState) (req : SpendRequest) : SpendRequest :=
  let same := fun (key : ReplayKey) => key.expiry == req.auth.expiry && key.principal.bytes == req.hot.bytes &&
    key.escape.any (·.bytes == req.escape.bytes)
  match (s.replayKeys.map ReplayRecord.key ++ s.retainedHistory.evaluated).find? same with
  | some { principal, escape := some escape, .. } => { req with hot := principal, escape }
  | _ => req

/-- Gate 12 of a ruling's worker: the slow result and the pair go into the admitted nonce generation of this
worker only. An unverified body cannot select another worker's ruling. -/
def NodeState.bindRuling (cfg : Config) (s : NodeState) (token : SpendToken) (req : SpendRequest)
    (tag carrier : Digest) (pin : PinVerdict) : NodeState :=
  if !s.rulingOwned token req then s else
  match s.intents.find? (fun i => i.nonceKey == req.auth.nonce && i.expiryWall == req.auth.expiry &&
      i.ruling && !i.retired && i.signatureTag == tag) with
  | none => s
  | some intent =>
    s.putIntent (s.bindIntent cfg (s.recorded req) { intent with
      carrierHash := carrier
      localDuress := pin == .duress })

/-- Gates 13 to 30 of a Spend whose intent gate 12 has bound. The binding is not looked up again: a pair
registered since then stays unnamed by a refusal at gate 13, 14 or 16. -/
def NodeState.ruleSpend (cfg : Config) (admitted : NodeState) (env : StepEnv)
  (req : SpendRequest) (intent : HolderIntent) (pin : PinVerdict) : Transition RelayDelivery := Id.run do
  let finish := admitted.publishSpend cfg req intent
  if let some reason := env.commitGate cfg admitted req.auth.expiry then
    return finish (.refused reason) true true
  if !env.pinBudgetOk then return finish (.refused .pinBudget) true true
  if pin == .invalid then return finish (.refused .pin) true true
  let reg := env.registrationSample admitted
  if let some reason := spendClockGate cfg reg req.auth.expiry then
    return finish (.refused reason) true true
  if req.hot.hasNonWitnessUtxo || req.escape.hasNonWitnessUtxo then
    return finish (.refused .malformed) false false
  if let some replay := admitted.acceptedReplay req.replayKey then
    let resident := replay.pair.bind (fun (h, e) => admitted.pair h e)
    let next := admitted.acceptanceSchedule cfg reg.nowEff (resident.map Prod.fst)
    let intent := { intent with
      localAccepted := true
      boundPair := replay.pair
      spendCommitId := replay.pair.map Prod.fst }
    return next.publishSpend cfg req intent replay.reply true true
  return admitted.freshSpend cfg reg req intent

def NodeState.spendOwnerWith (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest)
    (pin : PinVerdict) : Transition RelayDelivery :=
  match s.admitNonce cfg env (.spend req) with
  | .error reason => .refuse s reason
  | .ok (admitted, nonce) => Id.run do
    let request := Request.spend req
    if !request.fits cfg then return .refuse admitted .messageFit
    if !admitted.canRelay cfg request then return .refuse admitted .outboxCapacity
    if req.auth.expiry < env.nowEff + cfg.policy.deliveryHorizon then
      return admitted.relay cfg request (.refused .horizon)
    let intent := admitted.bindIntent cfg req (NodeState.spendIntent cfg env req nonce pin)
    return admitted.ruleSpend cfg env req intent pin

def NodeState.spendOwner (cfg : Config) (s : NodeState) (env : StepEnv) (req : SpendRequest) :
    Transition RelayDelivery :=
  s.spendOwnerWith cfg env req (cfg.crypto.pinVerdict req.pin)

def NodeState.ingressSpend (cfg : Config) (s : NodeState) (env : StepEnv)
    (token : SpendToken) (req : SpendRequest) : Transition RelayDelivery :=
  if !s.inFlightTokens.contains token || s.nonceLog.any (fun n => n.owner == some token) then
    .refuse s .saturated else
    let result := s.spendOwner cfg env req
    { result with state := result.state.releaseToken token }

def NodeState.setNonceOwner (s : NodeState) (key : Nonce) (owner : Option SpendToken)
    (relayBytes : Nat) : NodeState :=
  { s with nonceLog := s.nonceLog.map (fun n => if n.key == key then { n with owner, relayBytes } else n) }

abbrev NodeState.reserveRuling (cfg : Config) (s : NodeState) (env : StepEnv) (t : SpendToken)
    (req : SpendRequest) : Transition RelayDelivery := Id.run do
  let request := Request.spend req
  match s.admitNonce cfg env request with
  | .error reason => return .refuse (s.releaseToken t) reason
  | .ok (admitted, n) =>
    if !request.fits cfg then return .refuse (admitted.releaseToken t) .messageFit
    if !admitted.canRelay cfg request then return .refuse (admitted.releaseToken t) .outboxCapacity
    if req.auth.expiry < env.nowEff + cfg.policy.deliveryHorizon then
      return (admitted.releaseToken t).relay cfg request (.refused .horizon)
    let intent := NodeState.spendIntent cfg env req n .normal
    let next := (admitted.setNonceOwner n.key (some t) (NodeState.relayCost cfg request)).putIntent
      { intent with ruling := true, holders := [] }
    return ⟨next, .ok, []⟩

def NodeState.beginRuling (cfg : Config) (s : NodeState) (env : StepEnv) (t : SpendToken)
    (req : SpendRequest) : Transition RelayDelivery :=
  let samePermit := fun (owner : SpendToken) => owner.surface == t.surface && owner.permit == t.permit
  if t.permit ≥ t.surface.permitLimit cfg.limits.channelPermits ||
      s.nonceLog.any (fun n => n.owner.any samePermit) ||
      s.inFlightTokens.any (fun owner => samePermit owner && owner != t) then
    .refuse s .saturated
  else s.reserveRuling cfg env t req

def NodeState.endRulingWith (cfg : Config) (s : NodeState) (env : StepEnv) (t : SpendToken)
    (req : SpendRequest) (unwind : Bool) (pin : PinVerdict) : Transition RelayDelivery := Id.run do
  let tag := cfg.crypto.signatureTag req.auth.coordSig
  let some n := s.nonceLog.find? (fun n =>
    n.key == req.auth.nonce && n.expiry == req.auth.expiry && n.owner == some t)
    | return .refuse s .nonceReplay
  let some i := s.intents.find? (fun i =>
    i.nonceKey == n.key && i.expiryWall == n.expiry && some i.deadlineMono == n.monoDeadline &&
    i.ruling && !i.retired && i.signatureTag == tag && i.carrierHash == cfg.crypto.carrierHash req)
    | return .refuse s .nonceReplay
  let needPreflight := !unwind && !s.refusesSigning && !(pin == .invalid) && env.pinBudgetOk &&
    (env.commitGate cfg s req.auth.expiry).isNone
  if needPreflight && !s.inFlightTokens.contains t then return .refuse s .saturated
  let released := (s.setNonceOwner n.key none 0).releaseToken t
  if unwind then return ⟨released.putIntent i.retire, .ok, []⟩
  -- Gates 13 and 14 were decided under the commit hold. A Lockdown since then meets gate 15, which a
  -- request that they refused never reaches. Poison silences every answer.
  let refusedAtCommit := !s.poisoned && env.committed.any (fun clock =>
    clock.isSome || pin == .invalid || !env.pinBudgetOk)
  if s.refusesSigning && !refusedAtCommit then return .refuse (released.putIntent i.retire) .lockdown
  if (env.registrationSample s).nowMono ≥ i.deadlineMono then
    return .refuse (released.putIntent i.retire) .expiry
  if !(Request.spend req).fits cfg || NodeState.relayCost cfg (.spend req) != n.relayBytes then
    return .refuse (released.putIntent i.retire) .outboxCapacity
  return released.ruleSpend cfg env req
    { i with
      holders := [cfg.member.node], localDuress := pin == .duress
      relayReady := env.transport == .sent } pin

def NodeState.endRuling (cfg : Config) (s : NodeState) (env : StepEnv) (t : SpendToken)
    (req : SpendRequest) (unwind : Bool) : Transition RelayDelivery :=
  s.endRulingWith cfg env t req unwind (cfg.crypto.pinVerdict req.pin)

def NodeState.refreshReplacementOk (s : NodeState) (view : ChainView) (member : CheckedTx) : Bool :=
  view.unconfirmedClaims.isEmpty || view.allowedReplacement.any (fun id =>
    s.retainedHistory.accepted.any (fun old => old.txid == id && old.txClass == .refresh &&
      old.inputs == member.inputs && old.fee < member.fee))

def NodeState.registerRefresh (cfg : Config) (s : NodeState) (reg : StepEnv)
    (req : RefreshRequest) : Transition RelayDelivery := Id.run do
  if !reg.preflight.fresh then return .refuse s .preflight
  let s := if req.refresh.userSigOk cfg then s.evaluated req.replayKey cfg.policy.members.length else s
  match checkedMember cfg req.auth.expiry .refresh req.refresh reg.preflight.prevouts [] with
  | .error reason => return .refuse s reason
  | .ok member =>
    if !s.refreshReplacementOk reg.preflight member then return .refuse s .replacement
    if !member.inputs.all (reg.preflight.confirmedAge cfg.policy.refreshAge) then
      return .refuse s .refreshTooSoon
    if member.fee > cfg.policy.refreshRate * member.sizeUpper then return .refuse s .refreshRate
    let some partials := NodeState.signed cfg member | return .refuse s .signing
    if (Candidate.find s member.commitId).isSome then return .refuse s .identity
    if !s.candidateRoom cfg [member] then return .refuse s .candidateCapacity
    let candidate : Candidate := ⟨s.generation + 1, member, none, true, reg.nowEff,
      reg.nowMono, partials, [], false, false⟩
    let reply := Reply.accepted member.commitId none candidate.fireAt candidate.fireAt
    let next := { s with candidates := candidate :: s.candidates, generation := candidate.gen }
    let next := (next.retainMembers [member]).addReplay req.replayKey none reply
    return next.relay cfg (.refresh req) reply

abbrev NodeState.finishRefresh (cfg : Config) (s : NodeState) (env : StepEnv)
    (req : RefreshRequest) (subordinatedAtAdmission : Bool) : Transition RelayDelivery := Id.run do
  let r := Request.refresh req
  let reg := env.registrationSample s
  if let some reason := expiryGate cfg reg req.auth.expiry then return .refuse s reason
  if req.refresh.hasNonWitnessUtxo then return .refuse s .malformed
  if subordinatedAtAdmission || s.subordinated reg.nowEff then
    return s.relay cfg r (.refused .refreshSubordinated)
  if let some replay := s.acceptedReplay req.replayKey then return s.relay cfg r replay.reply
  if !s.historyRoom cfg reg.nowEff (s.evaluationFootprint cfg req.replayKey) then return s.relay cfg r (.refused .storeCapacity)
  return (s.prune cfg reg).registerRefresh cfg reg req

def NodeState.ingressRefresh (cfg : Config) (s : NodeState) (env : StepEnv)
    (req : RefreshRequest) : Transition RelayDelivery :=
  match s.admitNonce cfg env (.refresh req) with
  | .error reason => .refuse s reason
  | .ok (admitted, _) => Id.run do
    let r := Request.refresh req
    if !r.fits cfg then return .refuse admitted .messageFit
    if !admitted.canRelay cfg r then return .refuse admitted .outboxCapacity
    return admitted.finishRefresh cfg env req (admitted.subordinated env.nowEff)

def NodeState.beginRefresh (cfg : Config) (s : NodeState) (env : StepEnv) (owner : SpendToken)
    (req : RefreshRequest) : Transition RelayDelivery :=
  let r := Request.refresh req
  match s.admitNonce cfg env r with
  | .error reason => .refuse s reason
  | .ok (admitted, nonce) =>
    if !r.fits cfg then .refuse admitted .messageFit
    else if !admitted.canRelay cfg r then .refuse admitted .outboxCapacity
    else ⟨admitted.setNonceOwner nonce.key (some owner) (NodeState.relayCost cfg r), .ok, []⟩

def NodeState.endRefresh (cfg : Config) (s : NodeState) (env : StepEnv) (owner : SpendToken)
    (req : RefreshRequest) (subordinatedAtAdmission unwind : Bool) : Transition RelayDelivery := Id.run do
  let some nonce := s.nonceLog.find? (fun n => n.key == req.auth.nonce && n.owner == some owner &&
      n.expiry == req.auth.expiry && n.monoDeadline.isNone)
    | return .refuse s .nonceReplay
  let released := s.setNonceOwner nonce.key none 0
  if unwind then return ⟨released, .ok, []⟩
  if s.refusesSigning then return .refuse released .lockdown
  if NodeState.relayCost cfg (.refresh req) != nonce.relayBytes then return .refuse released .outboxCapacity
  return released.finishRefresh cfg env req subordinatedAtAdmission

end S25
