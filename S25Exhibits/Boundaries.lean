prelude
import S25Exhibits.Fixtures

namespace S25.Exhibits

def queryPrefix (cfg : FederationConfig) (world : Federation) : Federation :=
  let env := timeEnv 106 11
  let reads := [.pending, .events 0, .health, .ingressRefresh (refresh 15)]
  let queried := reads.foldl (fun w a => tryAction cfg w 1 env a) world
  doSpend cfg queried 1 env (sameBytesNewNonce spend 16)

def silentPrefix : Bool :=
  let ordinary := queryPrefix (federation false) (openSpend (federation false))
  let duress := queryPrefix (federation true) (openSpend (federation true))
  !ordinary.crossedCutoff && !duress.crossedCutoff &&
    (stateAt duress).armed && !(stateAt ordinary).armed &&
    ordinary.observations == duress.observations

def latchAtCutoff (cfg : FederationConfig) (world : Federation) : Federation :=
  tryAction cfg world 1 (timeEnv 117 22 {}) .deadlineTick

def noHeldQuorum (world : Federation) (member : Digest) : Bool :=
  world.exposedAuthority.isEmpty &&
    (Candidate.find (stateAt world) member).any (fun c => c.partials.isEmpty) &&
    (stateAt world).effectJournal.rows.isEmpty

def standaloneEscape : Bool :=
  let cfg := federation true
  let triggered := queryPrefix cfg (openSpend cfg)
  let cutoff := latchAtCutoff cfg triggered
  let rollback := tryAction cfg cutoff 1 (timeEnv 106 22) .health
  let env := timeEnv 117 22
  let quorum := localQuorum cfg rollback escapeId env
  let close := withFinal quorum escapeId (timeEnv 125 30)
  let sent := proposeAndSend cfg quorum escapeId close
  let late := tryAction cfg sent 1 { close with rawWall := 126 } (.handoffEffect (stateAt sent).effectJournal.cursor)
  noHeldQuorum cutoff escapeId && (stateAt rollback).lockedDown && rollback.crossedCutoff &&
    (stateAt cutoff).lastDeadlineTick == some 110 &&
    quorum.exposedAuthority.length == 3 &&
    ((stateAt sent).effectJournal.handoffs.map Prod.snd) == [.broadcast] &&
    lastBody late == some (.reply (.error .eligibility))

def cpfpFixture (deployment : Deployment := .fixture) (req : SpendRequest := spend) (wall := 122) :
    Federation × StepEnv :=
  let cfg := federation true {} deployment
  let atCutoff := latchAtCutoff cfg (openSpend cfg req)
  let id := escapeId req
  let ready := localQuorum cfg atCutoff id (timeEnv 117 22 (chain 2))
  let env := withFinal ready id (timeEnv wall (wall - 95) (chain 2)) false (custodianSession cfg ready req)
  let preWitness := (Candidate.find (stateAt ready) id).map (fun c => ⟨c.gen, c.checked, env.preflight.stamp⟩)
  (ready, { env with preflight := { env.preflight with preWitness } })

def cpfpExport : Bool :=
  let cfg := federation true
  let atCutoff := latchAtCutoff cfg (openSpend cfg)
  let (ready, env) := cpfpFixture
  let early := tryAction cfg ready 1 { env with rawWall := 121 } (.proposeAssemble escapeId)
  let proposal := tryAction cfg ready 1 env (.proposeAssemble escapeId)
  let id := (stateAt proposal).effectJournal.cursor
  let stale := tryAction cfg proposal 1 { env with preflight := { env.preflight with stamp := 2 } } (.handoffEffect id)
  let withSession := fun (change : OperatorSession → Option OperatorSession) => tryAction cfg proposal 1
    { env with preflight := { env.preflight with operator := env.preflight.operator.bind change } } (.handoffEffect id)
  let missing := tryAction cfg proposal 1 { env with preflight := { env.preflight with standaloneRate := none } } (.handoffEffect id)
  let invalid := withSession fun _ => none
  let forged := withSession fun s => some { s with authenticated := false }
  let otherVault := withSession fun s => some { s with wallet := s.wallet + 1 }
  let otherParent := withSession fun s => some { s with parent := s.parent + 1 }
  let unproven := tryAction cfg proposal 1 { env with preflight := { env.preflight with preWitness := none } } (.handoffEffect id)
  let exported := tryAction cfg proposal 1 env (.handoffEffect id)
  noHeldQuorum atCutoff escapeId && ready.exposedAuthority.length == 3 &&
    lastBody missing == some (.reply (.error .evidence)) &&
    (stateAt missing).effectJournal.handoffs.isEmpty &&
    lastBody early == some (.reply (.error .evidence)) &&
    lastBody stale == some (.reply (.error .evidence)) &&
    lastBody invalid == some (.reply (.error .evidence)) &&
    lastBody forged == some (.reply (.error .evidence)) &&
    lastBody otherVault == some (.reply (.error .evidence)) &&
    lastBody otherParent == some (.reply (.error .evidence)) &&
    lastBody unproven == some (.reply (.error .evidence)) && (stateAt unproven).effectJournal.handoffs.isEmpty &&
    ((stateAt exported).effectJournal.handoffs.map Prod.snd) == [.exportParent 70]

/-- `DUR-38`: the session's proof has to name the provisioned recipient and the exact parent, and
    it has to have run on the provisioned link. One that does not is refused like a missing one. -/
def custodianExport : Bool :=
  let cfg := federation true
  let (ready, env) := cpfpFixture
  let proposal := tryAction cfg ready 1 env (.proposeAssemble escapeId)
  let id := (stateAt proposal).effectJournal.cursor
  let handoff (edit : OperatorSession → OperatorSession) :=
    tryAction cfg proposal 1
      { env with preflight := { env.preflight with operator := env.preflight.operator.map edit } } (.handoffEffect id)
  let refused (world : Federation) :=
    lastBody world == some (.reply (.error .evidence)) && (stateAt world).effectJournal.handoffs.isEmpty
  let exported := handoff (fun session => session)
  let parent := (Candidate.find (stateAt ready) escapeId).map (·.checked.txid)
  env.preflight.operator.isSome &&
    refused (handoff ({ · with parent := 0 })) &&
    refused (handoff ({ · with recipient := 71 })) &&
    refused (handoff ({ · with link := .mutualTls 170 71 })) &&
    ((stateAt exported).effectJournal.handoffs.map Prod.snd) == [.exportParent 70] &&
    (exported.observations.getLast?).any (fun obs => obs.2.effects.any (fun effect =>
      match effect with
      | .exportParent 70 txid _ => some txid == parent
      | _ => false))

/-- `MAN-9`: a node provisioned with an escape operator is refused at load unless its delivery
    horizon ends strictly before its combine slack does. Without one the same timings load. -/
def closedWindowRefused : Bool :=
  let closed := { policy with deliveryHorizon := policy.slack }
  policy.valid && !closed.valid && { closed with escapeOperator := none }.valid

/-- `MAN-9`: a node without a duress delay is refused at load. One second passes. -/
def zeroDelayRefused : Bool :=
  !{ policy with duressDelay := 0 }.valid && { policy with duressDelay := 1 }.valid

/-- A Spend that lives long enough to be registered under the default combine slack. -/
def lateSpend : SpendRequest := spending 1 7 800 300

/-- `MAN-7`: at the default timings a below-floor Escape is exported from the first second past
    the delivery horizon to the last second of the combine slack, and at no other second. -/
def defaultWindowExport : Bool :=
  let cfg := federation true {} .defaults
  let (ready, env) := cpfpFixture .defaults lateSpend 178
  let id := escapeId lateSpend
  let T := (stateAt ready).overlayDeadline
  let clock (wall : Nat) := { env with rawWall := wall }
  let atHorizon := tryAction cfg ready 1 (clock (T + Figures.defaultDeliveryHorizon)) (.proposeAssemble id)
  let proposal := tryAction cfg ready 1 (clock (T + Figures.defaultDeliveryHorizon + 1)) (.proposeAssemble id)
  let effect := (stateAt proposal).effectJournal.cursor
  let handoff (wall : Nat) := tryAction cfg proposal 1 (clock wall) (.handoffEffect effect)
  let exported (world : Federation) := ((stateAt world).effectJournal.handoffs.map Prod.snd) == [.exportParent 70]
  let late := handoff (T + Figures.defaultCombineSlack + 1)
  T == 117 && lastBody atHorizon == some (.reply (.error .evidence)) &&
    exported (handoff (T + Figures.defaultDeliveryHorizon + 1)) &&
    exported (handoff (T + Figures.defaultCombineSlack)) &&
    lastBody late == some (.reply (.error .eligibility)) && (stateAt late).effectJournal.handoffs.isEmpty

def receiptBoundaries : Bool :=
  let cfg := federation true
  let base := stageSpend cfg
  let atE := transfer cfg base 2 1 80 (timeEnv 150 15) (carrier spend)
  let atD := transfer cfg base 2 1 81 (timeEnv 106 55) (carrier spend)
  let pruned := tryAction cfg atE 1 (timeEnv 151 15) .prunePass
  let corrected := held cfg pruned 1 3 4 (timeEnv 106 16) spend
  let live := fun w => (stateAt w).intents.any (fun i =>
    i.nonceKey == spend.auth.nonce && !i.retired && i.holders == [1])
  live atE && live atD && live pruned && (stateAt pruned).candidates.isEmpty &&
    (stateAt corrected).armed &&
    (stateAt corrected).intents.any (fun i => i.nonceKey == spend.auth.nonce && i.committed)

def settledStillCaps : Bool :=
  let cfg := federation true
  let base := stageSpend cfg
  let env := timeEnv 103 8
  let tx : VerifiedTx := ⟨spend.hot.tx, env.preflight.stamp, true, false⟩
  let settled := tryAction cfg base 1 env (.observeSettlement tx)
  let result := held cfg settled 1 2 3 (timeEnv 105 10) spend
  (Candidate.find (stateAt result) hotId).any (fun c => c.terminal && !c.wasBroadcast) &&
    (stateAt result).armed && (stateAt result).overlayDeadline == 117

/-- `SPN-33`: a later checked observation never revives a terminal ordinary candidate
    or its cleared Hold, and settlement leaves the ledger and history alone. -/
def terminalSurvivesLaterSettlement : Bool :=
  let cfg := federation false
  let base := openSpend cfg
  let env := timeEnv 106 11
  let settled := tryAction cfg base 1 env (.observeSettlement ⟨spend.hot.tx, env.preflight.stamp, true, false⟩)
  let later := tryAction cfg settled 1 env (.observeSettlement ⟨(refresh 9).refresh.tx, env.preflight.stamp, true, false⟩)
  (stateAt base).pendingLog.length == 1 &&
    [settled, later].all (fun w =>
      (Candidate.find (stateAt w) hotId).any (·.terminal) && (stateAt w).pendingLog.isEmpty &&
        (stateAt w).hotLedger == (stateAt base).hotLedger &&
        (stateAt w).retainedHistory == (stateAt base).retainedHistory)

def refreshCapacityWorld (swapped : Bool) : Federation :=
  let cfg := federation swapped { candidates := 3 }
  let starting := tryAction cfg (Federation.initial cfg) 1 (timeEnv 70 1) (.ingressRefresh (refresh 17 104))
  let staged := stageAll cfg starting (timeEnv 100 30) spend
  let opened := held cfg staged 1 2 3 (timeEnv 105 35) spend
  let env := timeEnv 106 36
  let tx : VerifiedTx := ⟨spend.hot.tx, env.preflight.stamp, true, false⟩
  tryAction cfg opened 1 env (.observeSettlement tx)

def expiredRefreshCapacity : Bool :=
  let test := fun swapped =>
    let cfg := federation swapped { candidates := 3 }
    let world := refreshCapacityWorld swapped
    let fresh := tryAction cfg world 1 (timeEnv 106 36) (.ingressRefresh (refresh 18))
    ((stateAt world).candidates.length == 3 &&
      (stateAt fresh).candidates.length == 3 &&
      !(stateAt fresh).candidates.any (fun c => c.checked.expiry == 104) &&
      !fresh.crossedCutoff, fresh.observations)
  let (left, leftObs) := test false
  let (right, rightObs) := test true
  left && right && leftObs == rightObs

def anotherPair (pin : UInt8) : SpendRequest :=
  { auth := auth 19 150, pin := [pin],
    hot := member [nextCoin] [out hotScript 800, out vaultScript 150] 19,
    escape := member [nextCoin] [out escapeScript 950] 20 }

def twoPairWorld (swapped : Bool) : Federation :=
  let cfg := federation swapped
  let first := openSpend cfg
  let req := anotherPair (if swapped then 8 else 7)
  let staged := stageAll cfg first (timeEnv 106 11) req
  held cfg staged 1 2 3 (timeEnv 107 12) req

def selectedPrune : Bool :=
  let normal := twoPairWorld false
  let armed := twoPairWorld true
  let normalAfter := tryAction (federation false) normal 1 (timeEnv 126 31) .prunePass
  let armedAfter := tryAction (federation true) armed 1 (timeEnv 126 31) .prunePass
  ((stateAt armed).selectedSlots.filter SelectedSlot.duress).length == 1 &&
    (stateAt armed).candidates.length == 4 &&
    (stateAt normalAfter).candidates.length == 4 &&
    (stateAt armedAfter).candidates.isEmpty &&
    (stateAt armedAfter).pendingLog.length == 2

def hotProposal : Federation × StepEnv × Nat :=
  let cfg := federation false
  let env := timeEnv 120 25
  let opening := openSpend cfg
  let world := localQuorum cfg opening hotId env
  let current := withFinal world hotId env
  let proposed := tryAction cfg world 1 current (.proposeAssemble hotId)
  (proposed, current, (stateAt proposed).effectJournal.cursor)

/-- `DUR-31`: the handoff and its backend answer are separate records under one
    effect id. Only a successful broadcast of the exact member marks it broadcast; a
    refusal leaves it retryable, and no answer changes exposure. -/
def separateBackendResult : Bool :=
  let (proposed, current, id) := hotProposal
  let handed := tryAction (federation false) proposed 1
    { current with preflight := { current.preflight with result := .unknown } } (.handoffEffect id)
  let s := stateAt handed
  let sent := s.recordBackendResult id .broadcast
  let refused := s.recordBackendResult id .refused
  s.effectJournal.handoffs == [(id, .broadcast)] && s.effectJournal.results.isEmpty &&
    s.hotLedger.any (fun r => r.member == hotId && r.exposed) &&
    (Candidate.find s hotId).any (fun c => !c.wasBroadcast) &&
    (Candidate.find sent hotId).any (·.wasBroadcast) && sent.hotLedger == s.hotLedger &&
    sent.effectJournal.results == [(id, .broadcast)] &&
    (Candidate.find refused hotId).any (fun c => !c.wasBroadcast) && refused.hotLedger == s.hotLedger &&
    s.recordBackendResult (id + 1) .broadcast == s

/-- Checked settlement records one effect id per live proposal even after repeated observations. -/
def repeatedSettlementKeepsOneEntry : Bool :=
  let cfg := federation false
  let (proposed, env, id) := hotProposal
  let tx : VerifiedTx := ⟨spend.hot.tx, env.preflight.stamp, true, false⟩
  let settled := tryAction cfg proposed 1 env (.observeSettlement tx)
  let repeated := tryAction cfg settled 1 env (.observeSettlement tx)
  (stateAt settled).effectJournal.settlements == [id] &&
    (stateAt repeated).effectJournal.settlements == [id]

/-- `DUR-31`, `SPN-39`: retries never exhaust the proposal journal. Each new proposal
    retires the answered ones with their records. -/
def retriesStayBounded : Bool :=
  let cfg := federation false
  let (proposed, current, _) := hotProposal
  let refused := { current with preflight := { current.preflight with result := .refused } }
  let attempt := fun (w : Federation) =>
    let handed := tryAction cfg w 1 refused (.handoffEffect (stateAt w).effectJournal.cursor)
    tryAction cfg handed 1 current (.proposeAssemble hotId)
  let after := attempt (attempt proposed)
  let j := (stateAt after).effectJournal
  lastBody after == some (.reply .ok) && j.proposals.length == 1 && j.handoffs.isEmpty && j.results.isEmpty &&
    (Candidate.find (stateAt after) hotId).any (fun c => !c.wasBroadcast)

def hotArmRace : Bool :=
  let cfg := federation false
  let (proposed, current, id) := hotProposal
  let r := spending 22 8 900
  let refused := stageAll cfg proposed current r
  let armed := held cfg refused 1 2 3 current r
  let poison := tryAction cfg proposed 1 current .poisonLatch
  let frozen := tryAction cfg armed 1 current (.handoffEffect id)
  let stopped := tryAction cfg poison 1 current (.handoffEffect id)
  (stateAt proposed).effectJournal.proposals.length == 1 && (stateAt armed).armed &&
    (stateAt frozen).effectJournal.handoffs.isEmpty &&
    (stateAt stopped).effectJournal.handoffs.isEmpty &&
    lastBody frozen == some (.reply (.error .eligibility)) &&
    lastBody stopped == some (.reply (.error .integrity))

def dualSurfaceRefresh : Bool :=
  let cfg := federation false
  let env := timeEnv 100 5
  let world := Federation.initial cfg
  let sign := token 1 .sign
  let channel := token 92 .channel
  let signOwned := tryAction cfg world 1 env (.acquireSpendToken sign)
  let signBlocked := tryAction cfg signOwned 1 env (.ingressRefresh (refresh 29))
  let signed := tryAction cfg signBlocked 1 env (.ingressSpend sign spend)
  let channelOwned := tryAction cfg signed 2 env (.acquireSpendToken channel)
  let channelBlocked := tryAction cfg channelOwned 2 env (.ingressRefresh (refresh 29))
  let relayed := transfer cfg channelBlocked 1 2 92 env (carrier spend)
  lastBody signBlocked == some (.reply (.refused (Refusal.signView .refreshSubordinated))) &&
    lastBody channelBlocked == lastBody signBlocked &&
    (stateAt signed).inFlightTokens.isEmpty &&
    (stateAt relayed 2).inFlightTokens.isEmpty &&
    (stateAt relayed 2).pendingLog.length == 1

def remoteQuorum : Federation :=
  let cfg := federation false
  let opened := held cfg (openSpend cfg) 4 1 2 (timeEnv 105 10) spend
  let env := timeEnv 120 25
  [2, 3, 4].foldl (fun w node =>
    deliverShares cfg (sendShares cfg w hotId node 1 env) hotId node 1 env) opened

def remoteOnlySubmission : Bool :=
  let cfg := federation false
  let ready := remoteQuorum
  let env := withFinal ready hotId (timeEnv 120 25) true none .refused
  let sent := proposeAndSend cfg ready hotId env
  let collected := tryAction cfg sent 1 (timeEnv 151 26) .prunePass
  (stateAt ready).effectJournal.rows.isEmpty &&
    (Candidate.find (stateAt ready) hotId).any (fun c => c.partials.length == 3) &&
    (stateAt sent).effectJournal.handoffs.length == 1 &&
    (Candidate.find (stateAt sent) hotId).any (fun c => !c.wasBroadcast) &&
    (stateAt collected).candidates.isEmpty &&
    (stateAt collected).hotLedger.any Reservation.exposed

def sharedMessage : Bool :=
  let cfg := federation false
  let r := { spend with auth := auth 28 151 }
  let first := openSpend cfg
  let second := stageAll cfg first (timeEnv 101 6) r
  let ready := held cfg second 1 2 3 (timeEnv 106 11) r
  let env := timeEnv 121 26
  let one := tryAction cfg ready 1 env (.authorizePartial hotId .localWitness)
  let two := tryAction cfg one 1 env (.authorizePartial (hotId r) .localWitness)
  hotId != hotId r && (stateAt two).effectJournal.rows.length == 2 &&
    two.exposedAuthority == one.exposedAuthority && one.exposedAuthority.length == 1

def protectedValueBoundary : Bool :=
  let cfg := federation true
  let cutoff := latchAtCutoff cfg (openSpend cfg)
  let base := timeEnv 117 22
  let heavy := { base with preflight := { base.preflight with watched := [firstCoin, nextCoin] } }
  let allowed := authorizeAt cfg cutoff 1 base escapeId .localWitness
  let denied := authorizeAt cfg cutoff 1 heavy escapeId .localWitness
  let c := Candidate.find (stateAt cutoff) escapeId
  c.any (fun c =>
    c.checked.outflow * 100 ≥ inputValue c.checked.inputFacts * policy.escapeCoverage &&
      (stateAt cutoff).protectedValue c.checked heavy.preflight == some 2000) &&
    lastBody allowed == some (.reply .ok) &&
    lastBody denied == some (.reply (.error .evidence)) &&
    denied.exposedAuthority.isEmpty


/-- `CHN-19` scripts of each standard type, plus witness version 2, a bare script, an
    `OP_RETURN` script and a bare script long enough for a three-byte length prefix. -/
def p2wpkhScript : Bytes := 0x00 :: 0x14 :: List.replicate 20 7
def p2wshScript : Bytes := 0x00 :: 0x20 :: List.replicate 32 7
def p2trScript : Bytes := 0x51 :: 0x20 :: List.replicate 32 7
def p2shScript : Bytes := [0xa9, 0x14] ++ List.replicate 20 7 ++ [0x87]
def p2pkhScript : Bytes := [0x76, 0xa9, 0x14] ++ List.replicate 20 7 ++ [0x88, 0xac]
def futureWitnessScript : Bytes := 0x52 :: 0x28 :: List.replicate 40 7
def bareScript : Bytes := [0x51]
def returnScript : Bytes := [0x6a, 0x01, 0x00]
def longBareScript : Bytes := List.replicate 253 0x51

/-- `CHN-19`: Bitcoin Core's default dust threshold for each script type, refused one sat
    below and accepted at the threshold, through the core's policy check and through the shared
    function the offline validator calls. An unspendable script has threshold zero, and an
    output must still be positive. -/
def dustThresholds : Bool :=
  let core := { policy with dustRelay := dustRelayFee }
  [(p2wpkhScript, 294), (p2wshScript, 330), (p2trScript, 330), (p2shScript, 540),
    (p2pkhScript, 546), (futureWitnessScript, 354), (bareScript, 474), (longBareScript, 1236),
    (returnScript, 1)].all fun (script, floor) =>
      dustThreshold script == (if script == returnScript then 0 else floor) &&
      !core.aboveDust ⟨script, floor - 1⟩ && core.aboveDust ⟨script, floor⟩ &&
      !aboveDust dustRelayFee ⟨script, floor - 1⟩ && aboveDust dustRelayFee ⟨script, floor⟩

/-- `SPN-26`: malformed outputs cannot take precedence over the fee cap or Hot budget. -/
def policyBeforeDust : Bool :=
  let coins : List Coin := [⟨firstCoin, none⟩]
  let check := fun outputs => checkedMember (config false) 150 .hot (member [firstCoin] outputs 1) coins []
  (check [out hotScript 1, out vaultScript 0] matches .error .fee) &&
    (check [out hotScript 900, out vaultScript 0] matches .error .hotBudget)

/-- `CHN-30`: a Hot spend with more vault outputs than inputs is refused for its class, which `SPN-24`
does not cache. Its shape comes first: one of those outputs without value is refused for that. -/
def fanOutIsClass : Bool :=
  let hot (last : Nat) := member [firstCoin] [out hotScript 790, out vaultScript 150, out vaultScript last] 1
  let check := fun last => checkedMember (config false) 150 .hot (hot last) [⟨firstCoin, none⟩] []
  check 50 matches .error .txClass && check 0 matches .error .txShape &&
    !{ spend with hot := hot 50 }.cacheableRefusal (config false) .txClass

end S25.Exhibits
