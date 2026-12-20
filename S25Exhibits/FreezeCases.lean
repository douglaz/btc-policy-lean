prelude
import S25Exhibits.Checkpoint

namespace S25.Exhibits

/-- The fixture spend, byte for byte, entered again under the Duress PIN. -/
def duressRetry : SpendRequest := { sameBytesNewNonce spend 30 with pin := [8] }

/-- The fixture spend registered under the Normal PIN on all five nodes and opened on each
    by three holders. Its Hold matures at wall 120, monotonic 25. -/
def openedByAll : Federation :=
  let cfg := federation false
  [4, 5].foldl (fun w n => held cfg w n 1 2 (timeEnv 105 10) spend) (openSpend cfg)

/-- Nodes 3, 4 and 5 take the Duress retry at `wall` and count each other as its holders one
    second later, which arms them. No frame of it is delivered to node 1 or 2. -/
def freezeThree (cfg : FederationConfig) (world : Federation) (wall mono : Nat) : Federation :=
  let staged := [3, 4, 5].foldl (fun w n => doSpend cfg w n (timeEnv wall mono) duressRetry) world
  [(3, 4, 5), (4, 3, 5), (5, 3, 4)].foldl (fun w (n, a, b) =>
    held cfg w n a b (timeEnv (wall + 1) (mono + 1)) duressRetry) staged

/-- Every step left that could add a Hot share: nodes 1 and 2 authorize and exchange theirs,
    then nodes 3, 4 and 5 are each asked to authorize for node 1. -/
def poolShares (cfg : FederationConfig) (world : Federation) (env : StepEnv) : Federation :=
  let exchanged := [(1, 2), (2, 1)].foldl (fun w (source, target) =>
    deliverShares cfg (sendShares cfg w hotId source target env) hotId source target env) world
  [3, 4, 5].foldl (fun w n => tryAction cfg w n env (.authorizePartial hotId (.publicTransport 1))) exchanged

/-- The replies to the last three steps of `poolShares`: those of nodes 3, 4 and 5. -/
def askedReplies (world : Federation) : List ObservationBody :=
  (world.observations.drop (world.observations.length - 3)).map (·.2.body)

/-- Nodes 3, 4 and 5 are armed and nodes 1 and 2 are not. -/
def armedSide (world : Federation) : Bool :=
  [3, 4, 5].all (fun n => (stateAt world n).armed) && [1, 2].all (fun n => !(stateAt world n).armed)

/-- The distinct signers whose authority for the Hot spend's first signing message is exposed. -/
def hotSigners (world : Federation) : List Digest :=
  ((world.exposedAuthority.filter (·.signingMessage == fixtureMessage spend.hot.tx firstCoin 0)).map
    (·.descriptorSigner)).eraseDups

def hotHandedOff (world : Federation) : Bool :=
  world.handoffs.any (fun h => h.2.member.tx == spend.hot.tx)

/-- Three of five nodes arm during the Hold, before any of them has authorized a Hot share, and
    are then cut off from the other two. At the matured Hold the candidate is eligible on nodes
    1 and 2 and would be on 3, 4 and 5 but for the arm. Two signers are all the federation ever
    exposes, so the proposal finds no quorum and nothing is handed off. -/
def partitionFreeze : Bool :=
  let cfg := federation false
  let frozen := freezeThree cfg openedByAll 106 11
  let atHold := timeEnv 120 25
  let pooled := poolShares cfg frozen atHold
  let proposed := tryAction cfg pooled 1 atHold (.proposeAssemble hotId)
  armedSide frozen && armedSide proposed && frozen.exposedAuthority.isEmpty &&
    [1, 2, 3, 4, 5].all (fun n =>
      let s := stateAt frozen n
      (Candidate.find s hotId).any (fun c =>
        c.eligible config { s with armed := false } atHold && c.eligible config s atHold == decide (n < 3))) &&
    askedReplies pooled == List.replicate 3 (.reply (.error .eligibility)) &&
    hotSigners proposed == [11, 12] && (hotSigners proposed).length < policy.threshold &&
    (Candidate.find (stateAt proposed) hotId).any (fun c => c.partials.map Share.signer == [12]) &&
    lastBody proposed == some (.reply (.error .quorum)) && !hotHandedOff proposed

/-- The same federation, but node 3 authorized its Hot share to node 1 after the Hold matured
    and before it armed. That one earlier share completes node 1's quorum: the freeze stops
    new shares, not one already exposed. -/
def exposedShareFinalizes : Bool :=
  let cfg := federation false
  let atHold := timeEnv 120 25
  let early := deliverShares cfg (sendShares cfg openedByAll hotId 3 1 atHold) hotId 3 1 atHold
  let frozen := freezeThree cfg early 121 26
  let late := timeEnv 123 28
  let pooled := poolShares cfg frozen late
  let sent := proposeAndSend cfg pooled hotId (withFinal pooled hotId late)
  hotSigners early == [13] && !(stateAt early 3).armed && armedSide frozen && armedSide sent &&
    frozen.inTransit.all (fun frame => frame.carrier.isLeft) &&
    askedReplies pooled == List.replicate 3 (.reply (.error .eligibility)) &&
    hotSigners sent == [13, 11, 12] && (hotSigners sent).length == policy.threshold &&
    hotHandedOff sent &&
    sent.handoffs.map (fun h => (h.1, h.2.witnesses.map (·.map Share.signer))) == [(1, [[11, 12, 13]])] &&
    (Candidate.find (stateAt sent) hotId).any Candidate.wasBroadcast

/-- A Duress request over the per-transaction cap: refused and never registered, while its
    holders are still counted. -/
def overCap (nonce : UInt8) (amount := 900) : SpendRequest := spending nonce 8 amount

/-- All five nodes take `req` at `wall`, and node 1 counts nodes 2 and 3 as its holders one
    second later. Returns the world before and after that count. -/
def refusedHolders (cfg : FederationConfig) (world : Federation) (wall mono : Nat)
    (req : SpendRequest) : Federation × Federation :=
  let staged := stageAll cfg world (timeEnv wall mono) req
  (staged, held cfg staged 1 2 3 (timeEnv (wall + 1) (mono + 1)) req)

/-- The refused request first seen at 100, before and after node 1's holder decision at 101. -/
def refusedArming : Federation × Federation :=
  refusedHolders (federation false) (Federation.initial (federation false)) 100 5 (overCap 5)

/-- A refused Duress request arms at the holder threshold and opens nothing. -/
def holderDecisionArmsOnDuress : Bool :=
  let (staged, decided) := refusedArming
  let s := stateAt decided
  lastBody staged == some (.reply (.refused (Refusal.signView .hotBudget))) &&
    !(stateAt staged).armed && s.armed && s.overlayDeadline == 150 &&
    s.intents.any (fun i => i.nonceKey == [5] && i.committed && i.localDuress && !i.localAccepted) &&
    s.candidates.isEmpty && s.pendingLog.isEmpty

/-- A second Duress decision on the armed node, at 111, computes a deadline of 160 afresh
    against the standing 150. The deadline stays where it was. -/
def armedDeadlineNeverLater : Bool :=
  let cfg := federation false
  let later := overCap 7 901
  let (staged, decided) := refusedHolders cfg refusedArming.2 110 15 later
  let before := stateAt staged
  let after := stateAt decided
  let fresh := (before.intents.find? (fun i => i.nonceKey == later.auth.nonce)).map (fun i =>
    before.computeDeadline config 111 (before.matchingIntents i))
  let bound := max before.overlayDeadline after.ratchet
  before.armed && before.overlayDeadline == 150 && after.ratchet == 111 &&
    fresh == some 160 && fresh.any (bound < ·) &&
    after.intents.any (fun i => i.nonceKey == later.auth.nonce && i.committed) &&
    after.overlayDeadline ≤ bound && after.overlayDeadline == before.overlayDeadline

/-- Lockdown stops a Refresh that is eligible in every other respect: without the cutoff tick
    the same node authorizes it at the same second. -/
def lockdownOnlyEscape : Bool :=
  let cfg := federation false
  let r := refresh 6 170
  let id := r.refresh.identity config r.auth.expiry
  let registered := tryAction cfg refusedArming.2 1 (timeEnv 145 50) (.ingressRefresh r)
  let cutoff := timeEnv 150 55
  let locked := tryAction cfg registered 1 cutoff .deadlineTick
  let refused := tryAction cfg locked 1 cutoff (.authorizePartial id .localWitness)
  let free := tryAction cfg registered 1 cutoff (.authorizePartial id .localWitness)
  let s := stateAt registered
  s.armed && s.overlayDeadline == 150 && !s.lockedDown && (stateAt locked).lockedDown &&
    (Candidate.find (stateAt locked) id).any (fun c => c.role == .refresh && c.opened && c.fireAt == 145) &&
    lastBody free == some (.reply .ok) && free.exposedAuthority.length == 1 &&
    lastBody refused == some (.reply (.error .eligibility)) && refused.exposedAuthority.isEmpty &&
    (stateAt refused).effectJournal.rows.isEmpty

/-- The deadline after a step does not say whether an Escape was still inside its window. On an
    armed node whose window closed at 125, a relayed fresh spend arrives at 130. The stale Escape
    is pruned first, and the acceptance then slides the due deadline to 130, so the step's time
    lies inside the window of the new deadline although the Escape is gone. Against the deadline
    held before the step the window had already closed. -/
def closedWindowSlides : Bool :=
  let cfg := federation true
  let armed := openSpend cfg
  let before := stateAt armed
  let header : ChannelHeader :=
    { peer := 2, authOk := true, nonce := 90 :: List.replicate 15 0, sentAt := 130 }
  let action := Action.receiveRelay header (.spend (spending 9 7 700 170)) (token 90 .channel)
  let after := stateAt (tryAction cfg armed 1 (timeEnv 130 35) action)
  action.channel && before.armed && before.overlayDeadline == 117 &&
    (Candidate.find before escapeId).any (fun c => c.role == .escape && c.opened &&
      (before.selectedSlot c).any SelectedSlot.duress) &&
    decide (before.overlayDeadline + policy.slack < 130) &&
    after.armed && after.overlayDeadline == 130 &&
    decide (130 ≤ after.overlayDeadline + policy.slack) &&
    (Candidate.find after escapeId).isNone

end S25.Exhibits
