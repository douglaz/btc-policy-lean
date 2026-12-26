import Operator.Status

/-! `watch`: the status poll on a timer. Every alert that is raised or cleared becomes one JSON
    line in a log, and a raised alert runs the operator's hook. Nothing the watch writes or hands
    to the hook holds a credential: it reads with them, and reports what the guardians answered. -/

namespace Operator.Watch

open Verifier

/-- One thing the desk must hear about. `key` names its instance and `level` how bad it is: the
    same key at another level is raised again. -/
structure Alert where
  kind : String
  key : String
  level : String
  summary : String
  /-- Further members of its log line, already encoded as JSON. -/
  members : List (String × String) := []

structure Settings where
  interval : Nat := 30
  count : Option Nat := none
  stale : Nat := 60
  burst : Nat := 3
  burstSecs : Nat := 300
  log : Option String := none
  hook : Option String := none
  hookSecs : Nat := 10
  journal : Option String := none

/-- What the watch remembers between polls. -/
structure Memory where
  active : List Alert := []
  /-- Recovery-path spends already reported, by transaction id. -/
  spends : List String := []
  /-- The highest reject count each guardian reported for each peer. -/
  counts : List ((Nat × Nat) × Nat) := []
  /-- Rejects first seen at a second, per guardian: `(second, guardian, rejects)`. -/
  rejects : List (Nat × Nat × Nat) := []
  /-- The last pending list read from each guardian. -/
  pending : List (Nat × List String) := []

private def guardianKey (index : Nat) : String := s!"guardian {index}"

private def endpoint (vault : Sealed) (index : Nat) : String :=
  ((item? vault.nodes index).bind (·.endpoints[0]?)).getD "?"

private def field (alert : StrictJson.Value) (name : String) : Option StrictJson.Value :=
  Json.field alert name

private def kindOf (alert : StrictJson.Value) : Option String := (field alert "kind").bind Json.text

private def quorum (rows : List Status.Row) (threshold : Nat) : Option Alert :=
  let n := rows.length
  let live := (rows.filter (·.live)).length
  let lost := n - live
  let down := (rows.filter (!·.live)).map (·.index)
  let summary := if live < threshold then
      s!"QUORUM LOST: {live} of {n} guardians can sign and {threshold} are needed; only Recovery after the timelock moves the coins"
    else if live == threshold then
      s!"guardians lost {lost} of {n}: quorum holds with none to spare; one more loss leaves Recovery as the only exit"
    else s!"guardians lost {lost} of {n}; {live - threshold} more can be lost before quorum is gone"
  if lost == 0 then none else some {
    kind := "QUORUM_LOSSES_REDUCED", key := "federation",
    level := if live < threshold then "quorum lost" else s!"{lost} lost", summary,
    members := [("lost", toString lost), ("live", toString live), ("threshold", toString threshold),
      ("guardians", Json.array (down.map toString))] }

/-- The reject counts a guardian now lists, highest per peer. -/
private def peerCounts (row : Status.Row) : List (Nat × Nat) :=
  row.alerts.foldl (fun counts alert =>
    if kindOf alert != some "CHANNEL_FRESHNESS_REJECT" then counts else
    match (field alert "peer_node_id").bind Json.nat, (field alert "reject_count").bind Json.nat with
    | some peer, some count =>
      match counts.find? (·.1 == peer) with
      | some (_, seen) => if seen < count then counts.map fun (p, c) => (p, if p == peer then count else c) else counts
      | none => counts ++ [(peer, count)]
    | _, _ => counts) []

/-- New rejects since the last poll, kept for the burst window, and the guardians whose rejects
    within the window reach the burst size. -/
private def freshness (settings : Settings) (memory : Memory) (rows : List Status.Row) (now : Nat) :
    Memory × List Alert := Id.run do
  let mut counts := memory.counts
  let mut rejects := memory.rejects.filter fun (at_, _, _) => now < at_ + settings.burstSecs
  for row in rows do
    for (peer, count) in peerCounts row do
      let seen := ((counts.find? (·.1 == (row.index, peer))).map (·.2)).getD 0
      if seen < count then
        rejects := rejects ++ [(now, row.index, count - seen)]
        counts := (counts.filter (·.1 != (row.index, peer))) ++ [((row.index, peer), count)]
  let alerts := (List.range rows.length).filterMap fun index =>
    let total := (rejects.filter (·.2.1 == index)).foldl (· + ·.2.2) 0
    if total == 0 || total < settings.burst then none else some {
      kind := "CHANNEL_FRESHNESS_REJECT_BURST", key := guardianKey index, level := "burst",
      summary := s!"watch observed {total} stale channel reject(s) from guardian {index} over " ++
        s!"{settings.burstSecs} s of polling, including any pre-existing rejects at first read: " ++
        "check that peer's clock and this link",
      members := [("guardian", toString index), ("rejects", toString total),
        ("window_secs", toString settings.burstSecs)] }
  return ({ memory with counts, rejects }, alerts)

/-- Recovery-path spends no earlier poll reported, one alert per transaction. -/
private def recoverySpends (memory : Memory) (rows : List Status.Row) : Memory × List Alert := Id.run do
  let mut spends := memory.spends
  let mut alerts := []
  for row in rows do
    for alert in row.alerts do
      if kindOf alert != some "RECOVERY_PATH_SPEND" then continue
      let some txid := (field alert "spend_txid").bind Json.text | continue
      if spends.contains txid then continue
      spends := spends ++ [txid]
      let outpoint := ((field alert "outpoint").bind Json.text).getD "?"
      alerts := alerts ++ [{
        kind := "RECOVERY_PATH_SPEND", key := txid, level := "spent",
        summary := s!"vault coin {outpoint} left by the recovery branch in {txid}, seen by guardian " ++
          s!"{row.index}: nobody should have moved it unless Recovery was run",
        members := [("guardian", toString row.index), ("spend_txid", Json.quote txid),
          ("outpoint", Json.quote outpoint)] }]
  return ({ memory with spends }, alerts)

/-- The conditions that hold now, and the events no earlier poll reported. -/
def assess (vault : Sealed) (settings : Settings) (memory : Memory) (poll : Status.Poll)
    (journal : List String) (now : Nat) :
    Memory × List Alert × List Alert :=
  let rows := poll.rows
  let down := rows.filterMap fun row => row.down.map fun why => {
    kind := "GUARDIAN_UNREACHABLE_OR_STALE", key := guardianKey row.index, level := why,
    summary := s!"guardian {row.index} {endpoint vault row.index}: {why}; it cannot sign until it answers " ++
      "with a fresh heartbeat",
    members := [("guardian", toString row.index), ("endpoint", Json.quote (endpoint vault row.index))] : Alert }
  -- Lockdown is a latch: a locked guardian that stops answering is still locked down.
  let latched := fun (row : Status.Row) => row.locked || (row.down.isSome &&
    memory.active.any fun alert => alert.kind == "LOCKED_DOWN" && alert.key == guardianKey row.index)
  let locked := (rows.filter latched).map fun row => {
    kind := "LOCKED_DOWN", key := guardianKey row.index, level := "latched",
    summary := s!"guardian {row.index} is locked down: it signs only the Escape",
    members := [("guardian", toString row.index)] : Alert }
  let unavailable := rows.filterMap fun row => do
    let kind := "AUTOMATIC_ESCAPE_UNAVAILABLE"
    let key := guardianKey row.index
    let some level := row.chainLevel | memory.active.find? (fun alert => alert.kind == kind && alert.key == key)
    if level == "ready" then none else some {
      kind, key, level,
      summary := s!"guardian {row.index}: Automatic Escape chain readiness is {level}",
      members := [("guardian", toString row.index)] }
  let pending := rows.map fun row =>
    (row.index, if row.pendingRead then row.pending else
      ((memory.pending.find? (·.1 == row.index)).map (·.2)).getD [])
  let unrequested := ((pending.flatMap (·.2)).eraseDups.filter (!journal.contains ·)).map fun id =>
    let witnesses := (pending.filter (·.2.contains id)).map (·.1)
    {
    kind := "UNREQUESTED_PENDING_COMMITMENT", key := id, level := "pending",
    summary := s!"commitment {id} was reported pending on guardians {witnesses}. " ++
      "This journal has no matching submission. Freeze before its Hold ends",
    members := [("commitment_id", Json.quote id),
      ("guardians", Json.array (witnesses.map toString))] : Alert }
  let (memory, bursts) := freshness settings memory rows now
  let (memory, spends) := recoverySpends memory rows
  ({ memory with pending },
    down ++ (quorum rows vault.threshold).toList ++ locked ++ unavailable ++ bursts ++ unrequested, spends)

/-- The alerts raised and cleared between two sets of conditions. -/
def changes (before now : List Alert) : List (String × Alert) :=
  let same := fun (a b : Alert) => a.kind == b.kind && a.key == b.key
  (now.filter (fun a => !before.any fun b => same a b && a.level == b.level)).map ("raised", ·) ++
    (before.filter (fun b => !now.any (same b))).map ("cleared", ·)

/-- One log line. -/
def line (at_ : Nat) (state : String) (alert : Alert) : String :=
  let members := [("at", toString at_), ("class", Json.quote alert.kind), ("state", Json.quote state),
    ("key", Json.quote alert.key), ("level", Json.quote alert.level), ("summary", Json.quote alert.summary)] ++
    alert.members
  "{" ++ ",".intercalate (members.map fun (name, value) => s!"{Json.quote name}:{value}") ++ "}"

private def append (path : String) (text : String) : Run Unit :=
  attempt (do
    let handle ← IO.FS.Handle.mk path .append
    handle.putStrLn text
    handle.flush) s!"cannot append to {path}"

@[extern "btc_policy_operator_kill_hook"]
private opaque killHook (pid : UInt32) : BaseIO Unit

@[extern "btc_policy_operator_isolate_hook"]
private opaque isolateHook : BaseIO Bool := pure false

/-- The hook runs as a program with two arguments, the class and the log line, and the same in
    its environment. No shell reads them. It gets `hookSecs` seconds, then it is killed. Its
    standard input is empty and its output goes nowhere, so it never interleaves with the watch's
    own lines (`OPR-87`). -/
private def runHook (command : String) (secs : Nat) (alert : Alert) (text : String) : IO (Option String) := do
  unless ← isolateHook do throw (IO.userError "cannot isolate the hook's file descriptors")
  let child ← IO.Process.spawn {
    cmd := command, args := #[alert.kind, text], stdin := .null, stdout := .null, stderr := .null,
    setsid := true, inheritEnv := false,
    env := #[("BTC_POLICY_ALERT_CLASS", some alert.kind), ("BTC_POLICY_ALERT_SUMMARY", some alert.summary),
      ("BTC_POLICY_ALERT_JSON", some text)] }
  let deadline := (← IO.monoMsNow) + secs * 1000
  repeat
    if let some code ← child.tryWait then
      return if code == 0 then none else some s!"exit {code}"
    if deadline ≤ (← IO.monoMsNow) then
      killHook child.pid
      let _ ← child.wait
      return some s!"killed after {secs} s"
    IO.sleep 50
  return some "unreachable"

private def report (settings : Settings) (at_ : Nat) (state : String) (alert : Alert) : Run Unit := do
  let text := line at_ state alert
  IO.println text
  if let some path := settings.log then append path text
  if state != "raised" then return
  let some command := settings.hook | return
  let failure ← match ← (runHook command settings.hookSecs alert text).toBaseIO with
    | .ok outcome => pure outcome
    | .error error => pure (some s!"did not start: {error}")
  if let some why := failure then
    let text := line at_ "hook-failed" { alert with members := alert.members ++ [("hook", Json.quote why)] }
    IO.println text
    if let some path := settings.log then append path text

private def journalRows (path : Option String) : Run (List String) := do
  let some path := path | return []
  -- A journal no submission has written yet is an empty one.
  unless ← System.FilePath.pathExists path do return []
  return ((← readText path).splitOn "\n").filter (· != "")

/-- Polls `count` times, or forever. Healthy when no alert was raised in the run. -/
def run (vault : Sealed) (key : Option Node.Secret.Key) (bearers : Nat → Option String)
    (settings : Settings) : Run (String × Bool) := do
  if let some path := settings.log then
    attempt (discard (IO.FS.Handle.mk path .append)) s!"cannot append to {path}"
  let net ← Net.open vault key bearers
  let mut memory : Memory := {}
  let mut raised := 0
  let mut polls := 0
  repeat
    if settings.count.any (· ≤ polls) then break
    if polls > 0 then
      for _ in [:settings.interval] do IO.sleep 1000
    let journal ← journalRows settings.journal
    let poll ← Status.poll net journal settings.stale
    let now ← Coordinator.unixNow
    let (next, conditions, events) := assess vault settings memory poll journal now
    let moved := changes memory.active conditions ++ events.map ("raised", ·)
    for (state, alert) in moved do
      report settings now state alert
    raised := raised + (moved.filter (·.1 == "raised")).length
    memory := { next with active := conditions }
    polls := polls + 1
    IO.println (s!"watch: poll {polls}: {(poll.rows.filter (·.live)).length} of {poll.rows.length} guardians " ++
      s!"can sign, {conditions.length} alert(s) active")
  return (if raised == 0 then "watch: ok" else s!"watch: ATTENTION, {raised} alert(s) raised", raised == 0)

end Operator.Watch
