prelude
import S25Core.State

namespace S25

def Transition.refuse (s : NodeState) (reason : Refusal) (escape := false) : Transition α :=
  ⟨s, .refused reason escape, []⟩

def NodeState.updateCandidate (s : NodeState) (id : Digest) (f : Candidate → Candidate) : NodeState :=
  { s with candidates := s.candidates.map (fun c => if c.id == id then f c else c) }

def NodeState.putIntent (s : NodeState) (i : HolderIntent) : NodeState :=
  { s with intents := i :: s.intents.filter (fun old => old.nonceKey != i.nonceKey) }

def Candidate.close (cfg : Config) (c : Candidate) : Nat :=
  min c.checked.expiry (c.fireAt + cfg.policy.slack)

def Candidate.inHotDomain (cfg : Config) (c : Candidate) (now : Nat) : Bool :=
  c.role == .hot && !c.wasBroadcast && now ≤ c.close cfg

def Candidate.holdMature (cfg : Config) (c : Candidate) (now : Nat) : Bool :=
  decide (c.reservedAt ≤ now ∧ cfg.policy.hold ≤ now - c.reservedAt)

def NodeState.pair (s : NodeState) (hot escape : Digest) : Option (Candidate × Candidate) := do
  let h ← Candidate.find s hot
  let e ← Candidate.find s escape
  if h.role == .hot && e.role == .escape &&
      h.pairSibling == some escape && e.pairSibling == some hot then
    some (h, e)
  else none

def NodeState.selectedSlot (s : NodeState) (c : Candidate) : Option SelectedSlot :=
  match c.role with
  | .escape => s.selectedSlots.find? (fun slot => slot.escapeId == c.id)
  | .hot => do
    let sibling ← c.pairSibling
    let (_, e) ← s.pair c.id sibling
    s.selectedSlots.find? (fun slot => slot.escapeId == e.id)
  | .refresh => none

def NodeState.delayedKeep (s : NodeState) (c : Candidate) (now : Nat) : Bool :=
  (s.selectedSlot c).any (fun slot => now ≤ slot.windowClose)

def NodeState.refund (s : NodeState) (rawWall : Nat) : NodeState :=
  { s with ledger := s.ledger.filter (fun row =>
      row.exposed || (Candidate.find s row.member).isSome || rawWall ≤ row.expiry) }

def NodeState.evict (s : NodeState) (id : Digest) (rawWall : Nat) : NodeState :=
  ({ s with candidates := s.candidates.filter (fun c => c.id != id) } : NodeState).refund rawWall

def ReplayRecord.live (row : ReplayRecord) (now : Nat) : Bool :=
  now < row.key.expiry

def NodeState.prune (cfg : Config) (s : NodeState) (env : StepEnv) : NodeState :=
  let candidates := s.candidates.filter (fun c =>
    (env.nowEff ≤ c.checked.expiry || s.delayedKeep c env.nowEff) &&
      !(s.armed && env.nowEff > s.overlayDeadline + cfg.policy.slack && (s.selectedSlot c).isSome))
  let replayKeys := s.replayKeys.filter (·.live env.nowEff)
  let pending := s.pendingLog.filter (fun p => env.nowEff ≤ p.expiry)
  let intents := s.intents.map (fun i =>
    if !i.ruling && env.nowMono ≥ i.deadlineMono then i.retire else i)
  let queue := s.effectJournal.queue.filter (fun row => env.nowEff ≤ row.row.originalDeadline)
  -- The installed worker releases its charge only after wiping the payload.
  let relays := s.effectJournal.relays.filter (fun relay => env.relayWorkerOwnsRows || env.nowEff ≤ relay.deadline)
  let journal := { s.effectJournal with queue, relays }
  ({ s with candidates, replayKeys, pendingLog := pending, intents, effectJournal := journal } : NodeState).refund env.rawWall

def NodeState.markExposed (s : NodeState) (id : Digest) : NodeState :=
  { s with ledger := s.ledger.markExposed id }

def NodeState.refreshWindows (cfg : Config) (s : NodeState) : NodeState :=
  { s with selectedSlots := s.selectedSlots.map (fun slot =>
      { slot with windowClose := s.overlayDeadline + cfg.policy.slack }) }

def NodeState.acceptanceSchedule (cfg : Config) (s : NodeState) (now : Nat)
    (hot : Option Candidate) : NodeState :=
  let seed := max s.ratchet now
  let deadline := match hot with
    | some c =>
      if s.armed && c.inHotDomain cfg seed then
        max (min s.overlayDeadline (c.fireAt - cfg.policy.epsilon)) now
      else s.overlayDeadline
    | none => s.overlayDeadline
  ({ s with ratchet := seed, overlayDeadline := deadline } : NodeState).refreshWindows cfg

def NodeState.matchingIntents (s : NodeState) (i : HolderIntent) : List HolderIntent :=
  match i.spendCommitId with
  | none => [i]
  | some id => i :: s.intents.filter (fun other =>
      other.nonceKey != i.nonceKey && other.spendCommitId == some id)

-- `DUR-13` selects in constant time. These compile to arithmetic on the flag's byte, with no branch on it.
-- They are not inlined, so that `tools/s25_gate.py` can read their compiled bodies.

@[noinline] def select (flag : Bool) (x y : Nat) : Nat :=
  x * flag.toUInt8.toNat + y * (flag.toUInt8 ^^^ 1).toNat

@[noinline] def least (x y : Nat) : Nat := select (decide (x ≤ y)) x y

@[noinline] def greatest (x y : Nat) : Nat := select (decide (x ≤ y)) y x

@[noinline] def either (a b : Bool) : Bool := decide (0 < a.toUInt8 ||| b.toUInt8)

/-- The pair duress bit (`DUR-5`). It reads every record, also after the first marked one. -/
def pairDuress (matching : List HolderIntent) : Bool :=
  matching.foldl (fun bit i => either bit i.localDuress) false

def Candidate.capDeadline (cfg : Config) (now deadline : Nat) (c : Candidate) : Nat :=
  if c.inHotDomain cfg now then least deadline (c.fireAt - cfg.policy.epsilon) else deadline

def NodeState.computeDeadline (cfg : Config) (s : NodeState) (now : Nat)
    (matching : List HolderIntent) : Nat :=
  let seed := max s.ratchet now
  let start := matching.foldl (fun t i => select i.localDuress (least t i.firstSeen) t) seed
  let ceiling := start + cfg.policy.duressDelay
  let capped := s.candidates.foldl (Candidate.capDeadline cfg seed) ceiling
  greatest capped now

def NodeState.holderDecision (cfg : Config) (s : NodeState) (now : Nat)
    (i : HolderIntent) : NodeState :=
  let matching := s.matchingIntents i
  let duress := pairDuress matching
  let computed := s.computeDeadline cfg now matching
  let deadline := select s.armed (greatest (least s.overlayDeadline computed) now) computed
  let candidates :=
    match i.boundPair with
    | some (hot, escape) =>
      if i.localAccepted && (s.pair hot escape).isSome then
        s.candidates.map (fun c => if c.id == hot || c.id == escape then { c with opened := true } else c)
      else s.candidates
    | none => s.candidates
  let slots := s.selectedSlots.map (fun slot =>
    if i.boundPair.any (fun pair => pair.2 == slot.escapeId) then
      { slot with duress := either slot.duress duress }
    else slot)
  let next := { s with
    armed := either s.armed duress
    ratchet := max s.ratchet now
    overlayDeadline := deadline
    selectedSlots := slots
    candidates }
  (next.refreshWindows cfg).putIntent { i.retire with committed := true }

def NodeState.countHolder (cfg : Config) (s : NodeState) (env : StepEnv)
    (peer : NodeId) (key : CarrierKey) : Option NodeState := do
  let i ← s.intents.find? (fun i => i.key == key)
  if i.retired || i.committed || i.ruling || !i.relayReady ||
      !i.holders.contains cfg.member.node || i.holders.contains peer ||
      env.nowEff ≥ i.expiryWall || env.nowMono ≥ i.deadlineMono then none
  else
    let holders := i.holders ++ [peer]
    let i := { i with holders }
    if holders.length ≥ cfg.policy.threshold then some (s.holderDecision cfg env.nowEff i)
    else some (s.putIntent i)

def NodeState.deadlineTick (s : NodeState) (env : StepEnv) : NodeState :=
  { s with
    lastDeadlineTick := if s.poisoned then s.lastDeadlineTick else
      some (max (s.lastDeadlineTick.getD 0) (env.rawWall / 10 * 10)) }

def NodeState.acquire (cfg : Config) (s : NodeState) (t : SpendToken) : Transition Empty :=
  let permits := t.surface.permitLimit cfg.limits.channelPermits
  if s.refusesSigning then .refuse s .lockdown
  else if t.permit ≥ permits ||
      s.inFlightTokens.any (fun owner => owner.surface == t.surface && owner.permit == t.permit) then
    .refuse s .saturated
  else ⟨{ s with inFlightTokens := t :: s.inFlightTokens }, .ok, []⟩

def NodeState.releaseToken (s : NodeState) (t : SpendToken) : NodeState :=
  { s with inFlightTokens := if s.nonceLog.any (fun n => n.owner == some t) then s.inFlightTokens
      else s.inFlightTokens.filter (· != t) }

def VerifiedTx.checked (env : StepEnv) (tx : VerifiedTx) : Bool :=
  tx.present && env.preflight.fresh && tx.stamp == env.preflight.stamp

/-- Checked presence, under the effect id of each live proposal for that transaction. One
    entry a proposal at most, so repeats add nothing and the proposal cap bounds the list. -/
def EffectJournal.settle (j : EffectJournal) (txid : Digest) : EffectJournal :=
  let present := fun (p : Proposal) => j.settlements.contains p.id || p.evidence.exact.member.txid == txid
  { j with settlements := (j.proposals.filter present).map Proposal.id }

def NodeState.settle (cfg : Config) (s : NodeState) (env : StepEnv) (v : VerifiedTx) : Transition Empty :=
  if !v.checked env then .refuse s .evidence else
    let txid := cfg.crypto.txid v.tx
    let inputs := v.tx.inputs.map Input.point
    let intersects := fun (points : List Outpoint) => points.any inputs.contains
    let pending := s.pendingLog.filter (fun p =>
      !(p.hotTxid == txid || p.escapeTxid == txid || intersects p.inputs))
    let candidates := s.candidates.map (fun c =>
      if c.role != .escape && (c.checked.txid == txid || intersects c.checked.inputs)
      then { c with terminal := true } else c)
    ⟨{ s with pendingLog := pending, candidates, effectJournal := s.effectJournal.settle txid }, .ok, []⟩

def Alert.isDiagnostic : Alert → Bool
  | .stale .. => true
  | .watch .. => false

def NodeState.appendAlertWith (s : NodeState) (capacity : Nat) (event : Alert) : NodeState :=
  if s.alertCursor ≥ maxU64 then s else
    let seq := s.alertCursor + 1
    let alerts :=
      if s.alerts.length < capacity then s.alerts ++ [⟨seq, event⟩]
      else if !event.isDiagnostic && capacity > 0 then s.alerts.drop 1 ++ [⟨seq, event⟩]
      else
        match s.alerts.find? (fun a => a.event.isDiagnostic) with
        | none => s.alerts
        | some oldest => s.alerts.filter (fun a => a.seq != oldest.seq) ++ [⟨seq, event⟩]
    { s with alertCursor := seq, alerts }

def NodeState.appendAlert (cfg : Config) (s : NodeState) (event : Alert) : NodeState :=
  s.appendAlertWith cfg.limits.alerts event

def NodeState.recordStaleWith (s : NodeState) (capacity peer water : Nat) (skew : Int) : NodeState :=
  let old := ((s.peerDiagState.find? (fun p => p.1 == peer)).map Prod.snd).getD {}
  let count := min maxU64 (old.count + 1)
  let fresh := old.water.all (· < water)
  let new : PeerDiag := ⟨count, if fresh then some water else old.water⟩
  let s := { s with peerDiagState := s.peerDiagState.map (fun p => if p.1 == peer then (peer, new) else p) }
  let event := Alert.stale peer water count skew
  if fresh then s.appendAlertWith capacity event
  else if old.water == some water then
    { s with alerts := s.alerts.map (fun a =>
        match a.event with
        | .stale p w .. => if p == peer && w == water then { a with event } else a
        | .watch .. => a) }
  else s

def NodeState.recordStale (cfg : Config) (s : NodeState) (peer water : Nat) (skew : Int) : NodeState :=
  s.recordStaleWith cfg.limits.alerts peer water skew

def NodeState.recordWatch (cfg : Config) (s : NodeState) (env : StepEnv)
    (v : VerifiedTx) (point : Outpoint) (script : Bytes) : Transition Empty :=
  if !v.checked env || !v.tx.inputs.any (fun input => input.point == point) ||
      !cfg.policy.vaultScripts.any (fun p => p.1 == script) then .refuse s .evidence
  else
    let txid := cfg.crypto.txid v.tx
    let recognized := s.retainedHistory.accepted.any (fun c => c.txid == txid && c.tx == v.tx)
    let duplicate := s.alerts.any (fun a => match a.event with
      | .watch t p .. => t == txid && p == point
      | .stale .. => false)
    if duplicate || (recognized && !v.recovery) then ⟨s, .ok, []⟩
    else ⟨s.appendAlert cfg (.watch txid point script v.recovery), .ok, []⟩

end S25
