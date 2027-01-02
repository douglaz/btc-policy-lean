import Node.S25.Http
import Verifier.CoreTransaction
import Verifier.Validate

namespace Tests.NodeTest.S25State

open Lean Node
open S25 (Crypto Surface)

private def check (condition : Bool) (diagnostic : String) : IO Unit :=
  unless condition do throw (IO.userError diagnostic)

private def crypto : Crypto :=
  { commitHash := Verifier.CoreTransaction.commitmentHash
    txid := fun tx => tx.locktime
    userSigHash := Verifier.CoreTransaction.userSignatureHash
    signingMessage := fun _ _ _ => 0
    verifyUser := fun _ _ => false
    verifyShare := fun _ _ _ => false
    signShare := fun _ _ => none
    checkCoordinator := fun _ _ => false
    carrierHash := fun _ => 0
    signatureTag := fun _ => 0
    claimTag := fun _ => 0
    pinVerdict := fun _ => .invalid }

def config : IO S25.Config := do
  let policy : S25.Policy := {
    wallet := 5, policyVersion := 2, members := [⟨0, 7⟩, ⟨1, 8⟩, ⟨2, 9⟩], threshold := 2
    vaultScripts := [([0, 32, 2], [2])], escapeScripts := [[3]], hotScripts := [[4]]
    hold := 30, slack := 20, duressDelay := 1, epsilon := 0, deliveryHorizon := 10, maxAge := 70
    hotWindow := 100, hotMaxTx := 10, hotMaxWindow := 20, refreshAge := 30, refreshRate := 1
    escapeCoverage := 51, escapeFloor := 1 }
  let .ok cfg := S25Config.checked policy 1 { channelPermits := 3 } crypto
    | throw (IO.userError "S25 test configuration refused")
  return cfg

private def join (job : Task (Except IO.Error α)) : IO α := do
  IO.ofExcept (← IO.wait job)

private def thread (run : Locks.Section → IO α) : IO α := do
  join (← Locks.spawn run)

private def request (reads : S25Http.Reads) (path : String) : IO Routes.Reply := do
  let some req := Http.request s!"GET {path} HTTP/1.1\r\nHost: localhost\r\n\r\n".toUTF8 0
    | throw (IO.userError "S25 HTTP request parse failed")
  reads.respond req

private def body (reply : Routes.Reply) : IO Json :=
  (Json.parse (String.fromUTF8! reply.body)).mapError IO.userError |> IO.ofExcept

private def health (reads : S25Http.Reads) (locked : Bool) (heartbeat : Option Nat) (wallet : Bool) :
    IO Bool := do
  let response ← request reads "/healthz"
  return response.status == 200 && (← body response) == Json.mkObj
    [("serving", toJson true), ("locked_down", toJson locked), ("last_deadline_tick", toJson heartbeat),
      ("setup_attempt", toJson (String.ofList (List.replicate 64 '0'))), ("vault_wallet_serving", toJson wallet),
      ("history_used", toJson (0 : Nat)), ("vault_chain_sync", .mkObj [("state", "never_synced"), ("percent", .null),
        ("automatic_escape_chain_ready", toJson false)])]

/-- Public PIN slots for fixtures that parse a configuration and classify no PIN. -/
def fixtureSlots : IO Configuration.PinSlots :=
  let slot := fun (byte : UInt8) =>
    ((⟨19, 1, 32, 1, 32⟩ : Argon2.Params), ByteArray.mk (Array.replicate 16 byte),
      ByteArray.mk (Array.replicate 32 byte), byte)
  Configuration.PinSlots.load (slot 1) (slot 2)

def startup (path : System.FilePath) : IO Unit := do
  let some input ← Verifier.readAtMost path Configuration.maxBytes
    | throw (IO.userError "S25 startup fixture exceeds the configuration limit")
  let .ok cfg := S25Config.parse input crypto (← fixtureSlots) | throw (IO.userError "S25 startup projection refused")
  let initial := S25Config.initial cfg
  check (cfg.policy.valid && cfg.policy.threshold == 2 && cfg.member.node == 0 &&
    cfg.policy.hotMaxWindow == 200000 && cfg.policy.hotWindow == 600 && cfg.policy.hold == 120 &&
    cfg.policy.vaultScripts.length == 1 && cfg.policy.escapeScripts.length == 6 &&
    cfg.policy.hotScripts.length == 6 && cfg.limits.channelPermits == 64 &&
    initial.peerDiagState.map Prod.fst == [1, 2] && initial.ledger.limit == 200000)
    "S25 startup projection lost sealed or local fields"
private def clockAndTick (cfg : S25.Config) : IO Unit := do
  let wall ← IO.mkRef 103
  let clock : Clock.Source := ⟨wall.get, pure (2 * Clock.second), Clock.second⟩
  let env ← S25Clock.sample clock { coordHighWater := 110, chanHighWater := 999 } S25Clock.noInput
  check (env.sample == ⟨103, 110, 1, 999⟩ &&
    (S25Clock.nowMono ⟨clock.origin⟩ (3 * Clock.second)).seconds == 2) "S25 typed clocks"
  let shared ← S25State.create cfg clock (pure false) (generationClaimed := true)
  let reads ← S25Http.create shared
  check (← health reads false none false) "S25 health before first tick"
  let targets ← IO.mkRef []
  let (tid, job) ← shared.startDeadline fun target => do
    let prior ← targets.get
    targets.set (prior ++ [target])
    match prior.length with
    | 0 => return true
    | 1 =>
      wall.set 98
      return true
    | 2 =>
      wall.set 125
      return true
    | _ => return false
  check (tid != (← IO.getTID) && (← join job) == 3 &&
    (← targets.get) == ([2, 3, 4, 5].map (· * Clock.second))) "S25 absolute deadline driver"
  shared.setWalletServing true
  check (← health reads false (some 120) true) "S25 heartbeat with unavailable backend"
  shared.poisonLatch
  wall.set 555
  thread shared.deadlineTick
  check (← health reads true (some 120) true) "S25 poisoned health heartbeat advanced"
  check ((← request reads "/pending").status == 500) "S25 pending disclosed state after poison"

/-- API-19: the heartbeat bucket of the guard word, as the native tick writes it and as a
    published deadline tick encodes it, reads back as the core's `NodeState.deadlineTick`:
    across bucket edges, a rolled-back wall clock, the largest wall value and poison. -/
private def heartbeatBucket : IO Unit := do
  let walls := [0, 9, 10, 19, 1765000000, 1765000009, 1764999990, 25, UInt64.size - 1]
  for poisoned in [false, true] do
    let native ← Poison.create false poisoned (pure true)
    let published ← Poison.create false poisoned (pure true)
    let mut core : S25.NodeState := { poisoned }
    for wall in walls do
      core := core.deadlineTick { rawWall := wall, nowEff := 0, nowMono := 0, chanHighWater := 0 }
      native.tick wall
      let _ ← published.publishDeadline false wall.toUInt64
      check ((← native.snapshot).heartbeat == core.lastDeadlineTick &&
        (← published.snapshot).heartbeat == core.lastDeadlineTick) "S25 heartbeat bucket differs from the core tick"

private def volatileLatch (cfg : S25.Config) : IO Unit := do
  let guardRef ← IO.mkRef (none : Option Poison.State)
  let seen ← IO.mkRef []
  let guard ← Poison.create false false do
    if let some guard ← guardRef.get then
      let snapshot ← guard.snapshot
      seen.modify (snapshot :: ·)
    return false
  guardRef.set (some guard)
  let state := { S25Config.initial cfg with armed := true, overlayDeadline := 210, ratchet := 205
                                            coordHighWater := 210 }
  S25State.publishThenPersist (m := BaseIO) (S25State.publishTick guard state ⟨113⟩) guard.persistPublication
  check ((← seen.get).map (fun s => (s.locked, s.heartbeat)) == [(true, some 110)])
    "S25 volatile latch was absent during persistence"
  S25State.publishThenPersist (m := BaseIO) (S25State.publishTick guard state ⟨108⟩) guard.persistPublication
  check ((← seen.get).length == 1 && (← guard.snapshot).heartbeat == some 110)
    "S25 deadline repeated persistence or moved a heartbeat backwards"
  let worker ← Locks.spawn fun worker => do
    let gates ← Locks.Gates.create guard
    gates.critical worker .sign (← Clock.system) do
      gates.critical worker .store (← Clock.system) do
        guard.fail .store (some .sign)
  join worker
  let closed ← guard.snapshot
  check (closed.locked && closed.poisoned && closed.heartbeat == some 110 && (← seen.get).length == 1)
    "S25 poison could not latch under both locks"
  let endGuard ← Poison.create false false (pure true)
  let _ ← S25State.publishTick endGuard (S25Config.initial cfg) ⟨S25.maxU64.toUInt64⟩
  check ((← endGuard.snapshot).heartbeat == some (S25.maxU64 / 10 * 10)) "S25 maximum wall bucket overflow"

private def projections (cfg : S25.Config) : IO Unit := do
  let point : S25.Outpoint := ⟨7, 2⟩
  let refresh : S25.RawMember := {
    bytes := .empty, tx := ⟨2, 0, [⟨point, 0xfffffffd⟩], [⟨[0, 32, 2], 480⟩]⟩
    facts := [⟨point, 480, [0, 32, 2], [2]⟩], userSigs := [[1]]
    sizeLower := 1, sizeUpper := 1, retainedBytes := 1 }
  let cfg := { cfg with crypto := { cfg.crypto with verifyUser := fun _ _ => true } }
  let .ok expired := S25.checkedMember cfg 199 .refresh refresh [] [point]
    | throw (IO.userError "S25 prune fixture could not check candidate")
  let candidate : S25.Candidate := ⟨1, expired, none, true, 180, 0, [], [], false, false⟩
  let pending : List S25.PendingEntry := [⟨8, 1, 2, 3, [], 200⟩, ⟨1, 2, 3, 4, [], 200⟩, ⟨4, 5, 6, 7, [], 199⟩]
  let reserved : List S25.Reservation := [⟨3, 1, 189, 0, false⟩, ⟨4, 1, 190, 0, false⟩, ⟨5, 1, 189, 0, true⟩]
  let some ledger := S25.HotLedger.check cfg.policy.hotMaxWindow reserved
    | throw (IO.userError "S25 test ledger refused")
  let state := { S25Config.initial cfg with
    candidates := [candidate], pendingLog := pending, coordHighWater := 200, ledger }
  let input := { S25Clock.noInput with rawWall := 190 }
  let pruned := S25State.pruneStep cfg state input
  check (pruned.state.candidates.isEmpty && pruned.state.pendingLog == pending.take 2 && pruned.effects.isEmpty)
    "S25 prune ignored effective expiry"
  check (pruned.state.hotLedger == reserved.drop 1) "S25 prune refunded at effective wall or refunded exposure"
  let pendingReply := S25Http.pendingReply (S25Http.pendingObs cfg state input)
  check (pendingReply.status == 200 && (← body pendingReply) ==
    Json.mkObj [("pending", toJson ([1, 8].map Routes.commitmentHex))]) "S25 pending JSON range or order"
  let shared ← S25State.create cfg ⟨pure 210, pure 0, 0⟩ (pure true)
  let reads ← S25Http.create shared
  let observed : S25.VerifiedTx := ⟨⟨2, 9, [⟨point, 0⟩], []⟩, 3, true, true⟩
  let note := fun worker evidence =>
    shared.recordAlert worker evidence observed point [0, 32, 2]
  discard <| thread fun worker => do
    let rejected ← note worker { fresh := true, stamp := 2 }
    check (rejected.body != .reply .ok) "S25 watchtower accepted stale evidence"
    let env : S25.ChainView := { fresh := true, stamp := 3 }
    let recorded ← note worker env
    check (recorded.body == .reply .ok) "S25 watchtower refused checked evidence"
    discard <| note worker env
    discard <| shared.prunePass worker
  let pendingResult ← request reads "/pending"
  check (pendingResult.status == 200 && (← body pendingResult) == Json.mkObj [("pending", .arr #[])])
    "S25 live empty pending JSON"
  let alerts ← request reads "/events?since=0"
  let leadingZeroes := String.join (List.replicate 63 "0")
  let entry := Json.mkObj [("kind", .str "RECOVERY_PATH_SPEND"), ("spend_txid", .str (leadingZeroes ++ "9")),
    ("outpoint", .str (leadingZeroes ++ "7:2")), ("script", .str "002002")]
  check (alerts.status == 200 && (← body alerts) ==
    Json.mkObj [("alerts", .arr #[entry]), ("cursor", toJson (1 : Nat))]) "S25 live alert JSON or deduplication"
  let cut ← request reads "/events?since=1"
  check (cut.status == 200 && (← body cut) ==
    Json.mkObj [("alerts", .arr #[]), ("cursor", toJson (1 : Nat))]) "S25 live events cursor"

private def detached (cfg : S25.Config) : IO Unit := do
  let shared ← S25State.create cfg ⟨pure 0, pure 0, 0⟩ (pure true)
  for surface in [Surface.sign, .channel] do
    let release ← IO.Promise.new
    let count := S25State.permitLimit cfg surface
    let mut jobs := []
    for _ in [:count] do
      let ready ← IO.Promise.new
      let job : Task (Except IO.Error (Option Unit)) ← shared.spawnOwner surface fun owner => do
        try
          check (← owner.acquireSpend) "S25 detached Spend token refused"
          check (!(← owner.acquireSpend)) "S25 duplicate Spend token admitted"
          ready.resolve ()
          IO.wait release.result!
          throw (IO.userError "S25 intentional detached failure")
        finally ready.resolve ()
      let _ ← IO.waitAny [ready.result?, job.map (fun _ => none) (sync := true)]
      jobs := job :: jobs
    let before ← thread shared.snapshot
    let excess ← join (← shared.spawnOwner surface fun _ => pure ())
    release.resolve ()
    for job in jobs do
      let .error error ← IO.wait job | throw (IO.userError "S25 detached failure was swallowed")
      check (toString error == "S25 intentional detached failure") (toString error)
    check (before.inFlightTokens.length == count && excess.isNone) "S25 detached owner released before job exit"
    let after ← thread shared.snapshot
    let next ← join (← shared.spawnOwner surface fun owner => do
      check (← owner.acquireSpend) "S25 detached Spend permit leaked on error"
      return owner.token)
    check (after.inFlightTokens.isEmpty && next.any (fun t => before.inFlightTokens.all (·.generation < t.generation)))
      "S25 detached Spend permit leaked on error"

private def poisonedPending (cfg : S25.Config) : IO Unit := do
  let started ← IO.Promise.new
  let resume ← IO.Promise.new
  let wall := do
    started.resolve ()
    IO.wait resume.result!
    return 0
  let shared ← S25State.create cfg ⟨wall, pure 0, 0⟩ (pure true)
  let reads ← S25Http.create shared
  let first ← IO.asTask (prio := .dedicated) (request reads "/pending")
  try
    IO.wait started.result!
    -- The second request must answer busy at once, not wait for or join the held snapshot.
    let second ← IO.asTask (prio := .dedicated) (request reads "/pending")
    let alarm ← IO.asTask (prio := .dedicated) (IO.sleep 2000)
    let busy ← IO.waitAny [second.map (·.toOption.map (·.status == 429)) (sync := true),
      alarm.map (fun _ => none) (sync := true)]
    check (busy == some true) "S25 pending admitted a second snapshot"
    -- API-18: the first snapshot holds the sign lock, and `/events` answers without it.
    let events := fun (label : String) => do
      let job ← IO.asTask (prio := .dedicated) (request reads "/events?since=0")
      let alarm ← IO.asTask (prio := .dedicated) (IO.sleep 2000)
      let status ← IO.waitAny [job.map (·.toOption.map (·.status)) (sync := true),
        alarm.map (fun _ => none) (sync := true)]
      check (status == some 200) s!"S25 events waited on the sign lock {label}"
    events "while it was held"
    shared.poisonLatch
    check ((← request reads "/pending").status == 500) "S25 pending returned busy after poison"
    events "after poison"
  finally
    resume.resolve ()
    discard <| join first

/-- MAN-23: wrong PINs inside the window lock the budget at the limit, a correct
    PIN neither resets nor charges it, and failures past the window are forgotten. -/
private def pinBudget : IO Unit := do
  let cfg : Budget.Config := { maxAttempts := 3, window := 100, backoff := [0, 2], lockout := 50 }
  let steps : List (Nat × Budget.Verdict) :=
    [(0, .wrong), (10, .normal), (20, .wrong), (30, .duress), (40, .wrong), (50, .normal), (93, .normal)]
  let run := fun (steps : List (Nat × Budget.Verdict)) => steps.foldl (fun (state, seen) (now, verdict) =>
    let charge := Budget.charge cfg state now verdict
    (charge.next, seen ++ [(charge.decision, charge.delay)])) (({} : Budget.State), [])
  check ((run [(0, .wrong), (20, .wrong), (40, .wrong), (50, .normal)]).2.map Prod.fst ==
    [.wrong, .wrong, .wrong, .locked]) "S25 PIN budget did not lock out at the attempt limit"
  check ((run [(0, .wrong), (10, .normal)]).1.failures == [0]) "S25 correct PIN reset the PIN attempt budget"
  let (state, decisions) := run steps
  check (decisions == [(.wrong, 0), (.pass, 0), (.wrong, 2), (.pass, 0), (.wrong, 2), (.locked, 0), (.pass, 0)])
    "S25 PIN budget charged a correct PIN or skipped its backoff"
  check ((Budget.charge cfg state 200 .wrong).next.lockedUntil == none)
    "S25 PIN budget kept failures past its window"

/-- A peer's report rises only when a message is given up with its last attempt unanswered,
    keeps its first second, and clears on the next reply. -/
private def peerReport : IO Unit := do
  let peers ← Health.Peers.create [1, 2]
  let row := fun (member : Nat) (since : Option Nat) =>
    s!"\{\"failing_since\":{since.elim "null" toString},\"member\":{member},\"ok\":{since.isNone}}"
  let reads := fun (since : Option Nat) =>
    return (← peers.report).compress == s!"[{row 1 since},{row 2 none}]"
  peers.attempted 1 true
  peers.gaveUp 1 50
  check (← reads none) "S25 peer report rose with the last attempt answered"
  peers.attempted 1 false
  check (← reads none) "S25 peer report rose before a message was given up"
  peers.gaveUp 1 60
  peers.gaveUp 1 70
  check (← reads (some 60)) "S25 peer report lost the second it first failed"
  peers.attempted 1 true
  check (← reads none) "S25 peer report outlived a reply"
  peers.attempted 1 false (some 90)
  peers.attempted 1 false (some 80)
  peers.expirePartials 80
  check (← reads none) "S25 peer report expired a partial at its deadline"
  peers.expirePartials 81
  check (← reads (some 81)) "S25 peer report missed an unanswered partial at expiry"
  peers.attempted 1 true
  peers.expirePartials 91
  check (← reads none) "S25 peer report expired a partial after a reply"

/-- `CHN-34`: a planned fee is a rate times the composer's size, so a guardian that bounds the same
    transaction higher would withhold its Escape. -/
private def sizeBounds : IO Unit := do
  for (threshold, nodes) in [(2, 3), (3, 5), (8, 15)] do
    let template : Verifier.VaultTemplate := {
      descriptor := "", userKey := "", threshold, nodeKeys := List.replicate nodes "", recoveryTimelock := 0, recoveryKeys := [] }
    for inputs in [1, 2, 3, 24, 260] do
      let bounds := fun user => Node.Request.witnessBounds (8 + S25.compactSizeLength inputs + 41 * inputs + 1)
        (34 * nodes + 152) threshold (List.replicate inputs user)
      let planned := fun witness => Verifier.finalizedVsize (witness template) inputs []
      check ([9, 71, 72].all (fun user => (bounds user).2 == planned Verifier.maximumWitness) &&
        (bounds 9).1 == planned Verifier.minimumWitness && (inputs < 4 || (bounds 71).1 < (bounds 72).1))
        "S25 a guardian and the composer bound a size differently"

private def historyLevels : IO Unit := do
  let limits : S25.Limits := {}
  let cases : List (Nat × (Nat → S25.HistoryFootprint)) := [
    (limits.historySlots, fun n => { records := n }),
    (limits.historyBytes, fun n => { bytes := n }),
    (limits.historyReferences, fun n => { references := n }),
    (limits.historyVariants, fun n => { variants := n }),
    (limits.historyEdges, fun n => { edges := n })]
  for (ceiling, charge) in cases do
    for (p, below) in [(50, 0), (80, 50), (95, 80)] do
      let first := (ceiling * p + 99) / 100
      check ((charge first).level limits == p && (charge (first - 1)).level limits == below)
        "S25 history accounting ceiling rounded to the wrong level"
  check (({ selections := limits.historySelections } : S25.HistoryFootprint).level limits == 0)
    "S25 history level counted selection slots"

def run : IO UInt32 := do
  historyLevels
  sizeBounds
  pinBudget
  peerReport
  let cfg ← config
  clockAndTick cfg
  heartbeatBucket
  volatileLatch cfg
  projections cfg
  detached cfg
  poisonedPending cfg
  IO.println "S25 state holder, deadline, poison, ownership and HTTP projections passed"
  return 0

end Tests.NodeTest.S25State
