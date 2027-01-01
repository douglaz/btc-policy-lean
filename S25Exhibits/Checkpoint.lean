prelude
import S25Exhibits.Fixtures

namespace S25.Exhibits

def normalHot : Bool :=
  let cfg := federation false
  let opened := openSpend cfg
  let beforeHold := tryAction cfg opened 1 (timeEnv 120 24) (.authorizePartial hotId .localWitness)
  let atHold := timeEnv 120 25
  let quorum := localQuorum cfg beforeHold hotId atHold
  let submitted := proposeAndSend cfg quorum hotId (withFinal quorum hotId atHold)
  lastBody beforeHold == some (.reply (.error .eligibility)) &&
    quorum.exposedAuthority.length == 3 &&
    (Candidate.find (stateAt submitted) hotId).any Candidate.wasBroadcast

def duressDecision : Bool :=
  let cfg := federation true
  let ordinary := openSpend (federation false)
  let armed := openSpend cfg
  (stateAt ordinary).armed == false && (stateAt armed).armed &&
    (stateAt armed).overlayDeadline == 117 &&
    (Candidate.find (stateAt armed) hotId).any Candidate.opened &&
    ordinary.observations == armed.observations

def refusedDecision : Bool :=
  let cfg := federation false
  let req := spending 5 8 900
  let accepted := openSpend cfg
  let refused := stageAll cfg accepted (timeEnv 106 11) req
  let decided := held cfg refused 1 2 3 (timeEnv 107 12) req
  (stateAt decided).armed &&
    (Candidate.find (stateAt decided) (hotId req)).isNone &&
    ((stateAt decided).intents.find? (fun i => i.nonceKey == req.auth.nonce)).any (fun i =>
      i.committed && i.retired && !i.localAccepted) &&
    lastBody refused == some (.reply (.refused (Refusal.signView .hotBudget)))

def preserveWitness : Bool :=
  let cfg := federation false
  let world := openSpend cfg
  let first := stateAt world
  let retried := stateAt (doSpend cfg world 1 (timeEnv 125 30) witnessRetry)
  let replayed := stateAt (doSpend cfg world 1 (timeEnv 125 30) (sameBytesNewNonce spend 4))
  first.candidates == retried.candidates && first.hotLedger == retried.hotLedger &&
    first.pendingLog == retried.pendingLog && first.candidates == replayed.candidates &&
    retried.replayKeys.length == first.replayKeys.length + 1

def registrationClock : Bool :=
  let cfg := federation false
  let ingress := timeEnv 100 5
  let registered := { ingress with registration := some (timeEnv 103 8).sample }
  let accepted := doSpend cfg (Federation.initial cfg) 1 registered spend
  let retry := doSpend cfg accepted 1 (timeEnv 105 10) (sameBytesNewNonce spend 34)
  let expected := some (.reply (.accepted hotId (some escapeId) 123 100))
  lastBody accepted == expected && lastBody retry == expected &&
    (stateAt accepted).intents.any (fun i => i.firstSeen == 100) &&
    (Candidate.find (stateAt accepted) hotId).any (fun c => c.fireAt == 123 && c.reservedAt == 8)

def exactDispatchRetry : Bool :=
  let cfg := federation false
  let atHold := timeEnv 120 25
  let world := openSpend cfg
  let queued := tryAction cfg world 1 atHold (.authorizePartial hotId (.publicTransport 2))
  let id := (stateAt queued).effectJournal.cursor
  let failed := tryAction cfg queued 1 { atHold with transport := .retry } (.dispatchPartial id)
  let retried := tryAction cfg failed 1 atHold (.dispatchPartial id)
  let original := (stateAt queued).effectJournal
  let retained := (stateAt failed).effectJournal
  let delivered := (stateAt retried).effectJournal
  original.queue.length == 1 && original.queue == retained.queue && original.rows == delivered.rows &&
    delivered.queue.isEmpty && delivered.partialAttempts == original.queue.map (fun entry =>
      ⟨id, entry.row.gen, 2, .sent⟩) &&
    retried.exposedAuthority == queued.exposedAuthority && queued.exposedAuthority.length == 1

def checkedSettlementRefresh : Bool :=
  let cfg := federation false
  let world := openSpend cfg
  let atHold := timeEnv 120 25
  let blocked := tryAction cfg world 1 atHold (.ingressRefresh (refresh 6))
  let tx : VerifiedTx := ⟨spend.hot.tx, atHold.preflight.stamp, true, false⟩
  let settled := [1, 2, 3].foldl (fun w n => tryAction cfg w n atHold (.observeSettlement tx)) blocked
  let r := refresh 7
  let refreshed := [1, 2, 3].foldl (fun w n => tryAction cfg w n atHold (.ingressRefresh r)) settled
  let id := r.refresh.identity config r.auth.expiry
  let quorum := localQuorum cfg refreshed id atHold
  let submitted := proposeAndSend cfg quorum id (withFinal quorum id atHold)
  lastBody blocked == some (.reply (.refused (Refusal.signView .refreshSubordinated))) &&
    (stateAt settled).pendingLog.isEmpty && (stateAt settled).hotLedger == (stateAt world).hotLedger &&
    (Candidate.find (stateAt settled) hotId).any (fun c => c.terminal && !c.wasBroadcast) &&
    (stateAt submitted).hotLedger == (stateAt world).hotLedger &&
    (Candidate.find (stateAt submitted) id).any (fun c => c.opened && c.wasBroadcast)

def missingPrevoutRefused : Bool :=
  let cfg := federation false
  let env := timeEnv 100 5 { chain with prevouts := [] }
  let initial := Federation.initial cfg
  let missing := doSpend cfg initial 1 env spend
  let claim := doSpend cfg initial 1
    { env with preflight := { env.preflight with unconfirmedClaims := [firstCoin.point] } } spend
  lastBody missing == some (.reply (.refused (Refusal.signView .replacement false (some ⟨.spend, [.input 0 .UNKNOWN_INPUT], false⟩)))) &&
    (stateAt missing).candidates.isEmpty && (stateAt claim).candidates.length == 2

def sharedOutboxCapacity : Bool :=
  let cfg := federation false { outboxBytes := 5000, relayBytes := 3000 }
  let opened := openSpend cfg
  let time := timeEnv 120 25
  let queued := tryAction cfg opened 1 time (.authorizePartial hotId (.publicTransport 2))
  let replay := sameBytesNewNonce spend 30
  let start := doSpend cfg opened 1 time replay
  let blocked := doSpend cfg queued 1 time replay
  (stateAt queued).effectJournal.queue.length == 1 &&
    lastBody start == some (.reply (.accepted hotId (some escapeId) 120 100)) &&
    lastBody blocked == some (.reply (.refused (Refusal.signView .outboxCapacity))) &&
    (stateAt blocked).nonceLog.any (fun n => n.key == replay.auth.nonce) &&
    !(stateAt blocked).intents.any (fun i => i.nonceKey == replay.auth.nonce)

/-- `STO-16`: a relay may bring the charge to its limit and not one byte over it. Then the next relay is
refused and a partial still passes. -/
def partialsPassFullRelays : Bool :=
  let replay := sameBytesNewNonce spend 30
  let cost := NodeState.relayCost (config false) (.spend replay)
  let cfg := federation false { relayBytes := cost }
  let short := federation false { relayBytes := cost - 1 }
  let time := timeEnv 120 25
  let held := doSpend cfg (openSpend cfg) 1 { time with transport := .retry } replay
  let blocked := doSpend cfg held 1 time (sameBytesNewNonce spend 31)
  let queued := tryAction cfg blocked 1 time (.authorizePartial hotId (.publicTransport 2))
  let over := doSpend short (openSpend short) 1 time replay
  cost == (Request.spend replay).padLength + 128 * 4 && (stateAt held).effectJournal.queueBytes == cost &&
    lastBody over == some (.reply (.refused (Refusal.signView .outboxCapacity))) &&
    (stateAt held).effectJournal.relays.length == 1 &&
    lastBody blocked == some (.reply (.refused (Refusal.signView .outboxCapacity))) &&
    (stateAt queued).effectJournal.queue.length == 1

def exactDecodedReplay : Bool :=
  let cfg := federation false
  let first := stageSpend cfg
  let retry := sameBytesNewNonce spend 31
  let changed := { retry with hot := { retry.hot with userSigs := [[]] } }
  let refused := doSpend cfg first 1 (timeEnv 101 6) changed
  let accepted := doSpend cfg first 1 (timeEnv 101 6) retry
  changed.hot.bytes == spend.hot.bytes &&
    lastBody refused == some (.reply (.refused (Refusal.signView .userSignature))) &&
    lastBody accepted == some (.reply (.accepted hotId (some escapeId) 120 100))

end S25.Exhibits
