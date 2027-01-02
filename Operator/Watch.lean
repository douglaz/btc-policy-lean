import Operator.WatchMemory

/-! `watch`: the status poll on a timer. Every alert that is raised or cleared becomes one JSON
    line in a log, and a raised alert runs the operator's hook. Nothing the watch writes or hands
    to the hook holds a credential or a text, id or number that a guardian chose (`OPR-8`, `OPR-87`). -/

namespace Operator.Watch

open Verifier

/-- One thing the desk must hear about. `key` names its instance and `level` how bad it is: the
    same key at another level is raised again, and so is one with something new behind it. -/
structure Alert where
  kind : String
  key : String
  level : String
  summary : String
  /-- The last poll did not have all that this alert stands for. -/
  renewed : Bool := false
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
  /-- What was consumed from each guardian, in node order. -/
  kept : List Kept := []
  /-- The reject count that each guardian's last answer gave for each peer, with the moment of that read. Every
      moment here is in milliseconds of the clock that is never set back. -/
  counts : List ((Nat × Nat) × Nat × Nat) := []
  /-- Rejects first seen at a moment, per guardian: `(moment, guardian, rejects)`. -/
  rejects : List (Nat × Nat × Nat) := []
  /-- The last pending list read from each guardian. -/
  pending : List (Nat × List String) := []

private def guardianKey (index : Nat) : String := s!"guardian {index}"

private def endpoint (vault : Sealed) (index : Nat) : String :=
  ((item? vault.nodes index).bind (·.endpoints[0]?)).getD "?"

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

/-- The rises of the reject counts, kept for the burst window, and the guardians whose rises within it reach
    the burst size. A rise counts at the moment at which its answer was read. The first count that a run reads for a peer is its baseline, and so is one after a longer
    pause and one below the last: rejects older than the run are no burst. -/
private def freshness (settings : Settings) (memory : Memory) (rows : List Status.Row) :
    Memory × List Alert := Id.run do
  let mut counts := memory.counts
  let mut rejects := memory.rejects
  for row in rows do
    let recent := fun (at_ : Nat) => row.heard ≤ at_ + settings.burstSecs * 1000
    rejects := rejects.filter fun (at_, index, _) => index != row.index || recent at_
    for (peer, count) in (row.queue.map (·.counts)).getD [] do
      if let some (_, seen, at_) := counts.find? (·.1 == (row.index, peer)) then
        if seen < count && recent at_ then
          rejects := rejects ++ [(row.heard, row.index, count - seen)]
      counts := ((row.index, peer), count, row.heard) :: counts.filter (·.1 != (row.index, peer))
  let alerts := (List.range rows.length).filterMap fun index =>
    let total := (rejects.filter (·.2.1 == index)).foldl (· + ·.2.2) 0
    if total == 0 || total < settings.burst then none else some {
      kind := "CHANNEL_FRESHNESS_REJECT_BURST", key := guardianKey index, level := "burst",
      summary := s!"guardian {index} refused at least {settings.burst} stale channel messages within " ++
        s!"{settings.burstSecs} s of this run: check its peers' clocks and links",
      members := [("guardian", toString index), ("window_secs", toString settings.burstSecs)] }
  return ({ memory with counts, rejects }, alerts)

/-- What each guardian listed at its last read, with whether that has something the read before it did
    not. A read that failed keeps what the last one gave. -/
private def lastRead (before : List (Nat × List String)) (rows : List Status.Row)
    (read : Status.Row → Option (List String)) : List (Nat × List String × (String → Bool)) :=
  rows.map fun row =>
    let kept := ((before.find? (·.1 == row.index)).map (·.2)).getD []
    (row.index, (read row).getD kept, (!kept.contains ·))

/-- What a line about a spend is worth (`OPR-82`). -/
private def hearsay : String :=
  "That is the word of the guardians, and one alone can invent it: look at the vault's coins with your own Bitcoin Core"

/-- The events that this poll consumes: at most one alert for each guardian and class. How many spends a
    guardian lists is its own choice and is not told, only how many guardians report the same ones. -/
private def events (memory : Memory) (poll : Status.Poll) : List Kept × List Alert :=
  let reads := poll.rows.map fun row =>
    let kept := (item? memory.kept row.index).getD {}
    (row.index, kept, row.queue.map kept.consume)
  let kept := reads.map fun (_, old, read) => (read.map (·.kept)).getD old
  let reporting := fun (id : String) => (kept.filter (·.listed.contains id)).length
  let alerts := reads.flatMap fun (index, _, read) => ((do
    let read ← read
    let members := [("guardian", toString index)]
    let spend := fun (kind summary : String) =>
      match read.fresh.filterMap fun (spend, id) =>
        -- `WTC-17`: the record explains no spend of the recovery branch.
        let explained := kind == "UNRECOGNIZED_SPEND" && poll.record.txids.contains spend.txid
        if spend.kind == kind && !explained then some (reporting id) else none with
      | [] => none
      | first :: rest =>
        let (low, high) := (rest.foldl min first, rest.foldl max first)
        let agreeing := if low == high then toString low else s!"{low} to {high}"
        some { kind, key := guardianKey index, level := s!"reported by {agreeing} of {poll.rows.length}",
               summary := s!"{summary}. {hearsay}", members : Alert }
    return [
      spend "RECOVERY_PATH_SPEND" (s!"guardian {index} reports that a vault coin left by the recovery branch, which " ++
        "needs two recovery keys"),
      spend "UNRECOGNIZED_SPEND" s!"guardian {index} reports that a vault coin left by a transaction it did not accept",
      read.gap.map fun level => {
        kind := "EVENT_GAP", key := guardianKey index, level, members
        summary := s!"guardian {index} lost alerts that this watch had not read, and a spend can be among them: " ++
          "look at the vault's coins with your own Bitcoin Core" }]) : Option (List (Option Alert))).getD []
  (kept, alerts.filterMap id)

/-- The conditions that hold now, and the events no earlier poll reported. -/
def assess (vault : Sealed) (settings : Settings) (memory : Memory) (poll : Status.Poll) :
    Memory × List Alert × List Alert :=
  let rows := poll.rows
  let down := rows.filterMap fun row => (row.down.map fun why => {
    kind := "GUARDIAN_UNREACHABLE_OR_STALE", key := guardianKey row.index, level := why,
    summary := s!"guardian {row.index} {endpoint vault row.index}: {why}; it cannot sign until it answers " ++
      "with a fresh heartbeat",
    members := [("guardian", toString row.index), ("endpoint", Json.quote (endpoint vault row.index))] : Alert }) <|>
    if row.queue.isSome then none else some {
      kind := "GUARDIAN_UNREACHABLE_OR_STALE", key := guardianKey row.index, level := "alerts not read"
      summary := s!"guardian {row.index} {endpoint vault row.index} answers and can sign, but gave no readable list " ++
        "of its alerts: this watch hears of no spend from it"
      members := [("guardian", toString row.index), ("endpoint", Json.quote (endpoint vault row.index))] }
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
  let history := rows.filterMap fun row => do
    let kind := "HISTORY_NEARLY_FULL"
    let key := guardianKey row.index
    let some used := row.history | memory.active.find? (fun alert => alert.kind == kind && alert.key == key)
    let level ← used.warning
    return {
      kind, key, level, summary := s!"guardian {row.index}: history is {level}",
      members := [("guardian", toString row.index)] }
  let peers := List.range rows.length
  let failing := rows.flatMap fun row => peers.filterMap fun peer => do
    let kind := "PEER_DELIVERY_FAILING"
    let key := s!"{guardianKey row.index} peer {peer}"
    -- Only a row that says so ends it: an unreachable guardian says nothing of its links.
    let some (_, fails) := row.links.find? (·.1 == peer)
      | memory.active.find? (fun alert => alert.kind == kind && alert.key == key)
    if !fails then none else some {
      kind, key, level := "failing",
      summary := s!"guardian {row.index} gave up a delivery to guardian {peer} and has had no reply from it " ++
        "since: check the link between them",
      members := [("guardian", toString row.index), ("peer", toString peer)] }
  let pending := lastRead memory.pending rows fun row => if row.pendingRead then some row.pending else none
  -- The guardian chooses how many it lists, so the number is told nowhere. One more raises the alert again.
  let unrequested := pending.filterMap fun (index, ids, fresh) =>
    let foreign := ids.filter (!poll.record.ids.contains ·)
    if foreign.isEmpty then none else some {
      kind := "UNREQUESTED_PENDING_COMMITMENT", key := guardianKey index, level := "unrequested",
      renewed := foreign.any fresh
      summary := s!"guardian {index} holds a commitment that this journal did not submit. " ++
        "Freeze before the Hold ends; `pending` compares the guardians",
      members := [("guardian", toString index)] : Alert }
  let (memory, bursts) := freshness settings memory rows
  let (kept, spends) := events memory poll
  ({ memory with kept, pending := pending.map fun (index, ids, _) => (index, ids) },
    down ++ (quorum rows vault.threshold).toList ++ locked ++ unavailable ++ history ++ failing ++ bursts ++ unrequested, spends)

/-- The alerts raised and cleared between two sets of conditions. -/
def changes (before now : List Alert) : List (String × Alert) :=
  let same := fun (a b : Alert) => a.kind == b.kind && a.key == b.key
  (now.filter (fun a => a.renewed || !before.any fun b => same a b && a.level == b.level)).map ("raised", ·) ++
    (before.filter (fun b => !now.any (same b))).map ("cleared", ·)

/-- One log line. -/
def line (at_ : Nat) (state : String) (alert : Alert) : String :=
  let members := [("at", toString at_), ("class", Json.quote alert.kind), ("state", Json.quote state),
    ("key", Json.quote alert.key), ("level", Json.quote alert.level), ("summary", Json.quote alert.summary)] ++
    alert.members
  "{" ++ ",".intercalate (members.map fun (name, value) => s!"{Json.quote name}:{value}") ++ "}"

/-- Tells standard error, which stops nothing when it is gone. -/
private def note (text : String) : BaseIO Unit := discard (Coordinator.write? IO.getStderr s!"watch: {text}\n")

/-- One place where the lines of the watch go: standard output or the log. -/
private structure Output where
  name : String
  /-- Writes and flushes a text. -/
  write : String → IO Unit
  /-- The last write failed, and can have left a part of its line. -/
  broken : IO.Ref Bool

/-- Writes one line from the start of a line: a broken one is ended first. True when the output took and flushed
    it whole. A failure is told once, until the output works again. -/
private def Output.take (output : Output) (text : String) : BaseIO Bool := do
  let broken ← output.broken.get
  let written ← (output.write s!"{if broken then "\n" else ""}{text}\n").toBaseIO
  output.broken.set !written.isOk
  if let .error error := written then
    unless broken do note s!"{output.name} did not take a line: {error}"
  return written.isOk

/-- Ends the last line of a log when an earlier run left it broken. One that cannot be read back is taken as broken. -/
private def endLine (path : String) : IO Unit := do
  unless (← System.FilePath.metadata path).type == .file do return
  let last ← (IO.FS.withFile path .read fun file => do
    let mut last : UInt8 := 10
    repeat
      let some byte := (← file.read 65536).data.back? | break
      last := byte
    return last).toBaseIO
  unless last.toOption == some 10 do IO.FS.withFile path .append fun file => do file.putStr "\n"; file.flush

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

/-- Polls `count` times, or forever. True when no alert was raised in the run. A run ends with the poll of a line
    that no output took: nobody can hear it any more. One without an alert is refused at its end when standard
    output did not take its last lines. -/
def run (vault : Sealed) (key : Option Node.Secret.Key) (bearers : Nat → Option ByteArray)
    (settings : Settings) : Run Bool := do
  let file := settings.journal.map (filePath vault)
  let lock ← file.mapM takeLock
  let mut memory : Memory := { kept := ← (file.mapM (load vault) : Run (Option (List Kept))).map (·.getD []) }
  -- A file that cannot be replaced is refused now, and not found out after the first alert.
  if let some file := file then save vault file memory.kept
  if let some path := settings.log then
    attempt (discard (IO.FS.Handle.mk path .append)) s!"cannot append to {path}"
    -- Again, now that every file is there: a symbolic link to one that was not led nowhere before.
    checkLog vault settings.journal settings.log
    attempt (endLine path) s!"cannot append to {path}"
  let net ← Net.open vault key bearers
  let screen : Output := {
    name := "standard output", broken := ← IO.mkRef false
    write := fun text => do let out ← IO.getStdout; out.putStr text; out.flush }
  let log ← settings.log.mapM fun path => return {
    name := path, broken := ← IO.mkRef false
    write := fun text => IO.FS.withFile path .append fun file => do file.putStr text; file.flush : Output }
  -- One output that took the line is enough, and each is asked.
  let tell := fun (text : String) => (do return (← (screen :: log.toList).mapM (·.take text)).any id : BaseIO Bool)
  let held ← IO.mkRef (← Status.journalRows settings.journal)
  let lost ← IO.mkRef false
  -- `OPR-87`: a record that cannot be read any more is told once, and what was last read of it still counts.
  let journal : Run Record.Held := tryCatch
    (do let record ← Status.journalRows settings.journal; held.set record; lost.set false; return record)
    fun reason => do
      unless ← lost.get do note s!"{reason}. The watch goes on with what it read of it before"
      lost.set true
      held.get
  let mut raised := 0
  let mut polls := 0
  let mut shown := true
  repeat
    if settings.count.any (· ≤ polls) then break
    if polls > 0 then
      for _ in [:settings.interval] do IO.sleep 1000
    let poll ← Status.poll net journal settings.stale
    let now ← Coordinator.unixNow
    let (next, conditions, events) := assess vault settings memory poll
    let moved := changes memory.active conditions ++ events.map ("raised", ·)
    let mut heard := true
    for (state, alert) in moved do
      unless ← tell (line now state alert) do heard := false
    let raises := (moved.filter (·.1 == "raised")).map (·.2)
    if let some command := settings.hook then
      for alert in raises do
        let failure ← match ← (runHook command settings.hookSecs alert (line now "raised" alert)).toBaseIO with
          | .ok outcome => pure outcome
          | .error error => pure (some s!"did not start: {error}")
        if let some why := failure then
          unless ← tell (line now "hook-failed" { alert with members := alert.members ++ [("hook", Json.quote why)] }) do
            heard := false
    raised := raised + raises.length
    memory := { next with active := conditions }
    -- Last, so that a run that ends before this leaves its events to the next one.
    if let (true, some file) := (heard, file) then
      try save vault file memory.kept
      catch reason => note s!"{reason}: the next poll tries again"
    polls := polls + 1
    shown ← screen.take (s!"watch: poll {polls}: {(poll.rows.filter (·.live)).length} of " ++
      s!"{poll.rows.length} guardians can sign, {conditions.length} alert(s) active")
    unless heard do throw "the watch ends: nothing took a line of its last poll. The next run tells its events again"
  -- The lock is held to here.
  if let some lock := lock then attempt lock.unlock "cannot release the lock"
  let last ← screen.take (if raised == 0 then "watch: ok" else s!"watch: ATTENTION, {raised} alert(s) raised")
  unless raised > 0 || (shown && last) do throw "standard output did not take the last line of the watch, which raised no alert"
  return raised == 0

end Operator.Watch
