import Operator.Coordinator

/-! One poll of every guardian's read surfaces, and what the answers mean for the vault. -/

namespace Operator.Status

open Verifier

/-- A spend as a guardian reports it, known by these three members (`API-18`, `OPR-87`). -/
structure Spend where
  kind : String
  txid : String
  outpoint : String

/-- One readable `/events` answer (`OPR-87`). -/
structure Queue where
  cursor : Nat
  /-- How many events came with the cursor. -/
  held : Nat
  spends : List Spend := []
  /-- The highest channel reject count listed for each peer, and 0 for a peer that certainly had none. -/
  counts : List (Nat × Nat) := []

inductive HistoryLevel where
  | belowHalf | half | nearlyFull | critical | unreported
  deriving BEq

def HistoryLevel.read (value : Option Nat) : HistoryLevel :=
  match value with
  | some 0 => .belowHalf
  | some 50 => .half
  | some 80 => .nearlyFull
  | some 95 => .critical
  | _ => .unreported

def HistoryLevel.low : HistoryLevel → Bool
  | .belowHalf | .half => true
  | _ => false

def HistoryLevel.warning : HistoryLevel → Option String
  | .nearlyFull => some "80 percent or more"
  | .critical => some "95 percent or more"
  | .unreported => some "not reported"
  | _ => none

private def HistoryLevel.text (level : HistoryLevel) : String :=
  "history: " ++ match level with
  | .belowHalf => "less than 50 percent used"
  | .half => "50 percent or more used"
  | .nearlyFull => "80 percent or more used"
  | .critical => "95 percent or more used"
  | .unreported => "not reported"

structure Row where
  index : Nat
  line : String
  /-- Answers its reads and is not poisoned or stale: it can still sign. -/
  live : Bool
  locked : Bool
  healthy : Bool
  pending : List String
  /-- Why the guardian cannot sign, when it cannot. -/
  down : Option String := none
  /-- Its alert queue, when that answer was readable, whatever a later health read gave. -/
  queue : Option Queue := none
  pendingRead : Bool := false
  /-- The chain readiness level from an answering health surface. -/
  chainLevel : Option String := none
  /-- When the read of its alerts ended, in milliseconds of the clock that is never set back. -/
  heard : Nat
  /-- Each peer whose delivery row the last health answer had, and whether that link is failing (`API-19`). -/
  links : List (Nat × Bool) := []
  /-- None when the health answer itself could not be read. -/
  history : Option HistoryLevel := none

private def flag (value : StrictJson.Value) (name : String) : Option Bool :=
  match Json.field value name with
  | some (.bool b) => some b
  | _ => none

/-- The closed readiness level and its description, from one complete `API-19` report. -/
private def chainSync (health : StrictJson.Value) : String × String := Id.run do
  let unread := ("not reported", "VAULT CHAIN SYNC NOT REPORTED: Automatic Escape readiness unknown")
  let some sync := Json.field health "vault_chain_sync" | return unread
  let percent := match Json.field sync "percent" with
    | some .null => some none
    | value => (value.bind Json.nat).filter (· ≤ 100) |>.map some
  let some percent := percent | return unread
  let part := (percent.map fun n => s!" {n}%").getD ""
  let some state := (Json.field sync "state").bind Json.text | return unread
  return match state, flag sync "automatic_escape_chain_ready" with
    | "ready", some true => if part == "" then (state, "vault coins at the tip") else unread
    | "catching_up", some false => if part == "" then
        (state, "VAULT COINS STILL CATCHING UP: AUTOMATIC ESCAPE UNAVAILABLE") else unread
    | "scanning", some false => (state, s!"SCANNING{part}: AUTOMATIC ESCAPE UNAVAILABLE until the scan ends")
    | "stalled", some false => (state, s!"SCAN STALLED{part}: AUTOMATIC ESCAPE UNAVAILABLE")
    | "never_synced", some false => if part == "" then
        (state, "NEVER SYNCED: AUTOMATIC ESCAPE UNAVAILABLE") else unread
    | _, _ => unread

/-- A `/healthz` answer that has every member of `API-19` in its form. -/
private structure Health where
  serving : Bool
  locked : Bool
  wallet : Bool
  tick : Option Nat
  chain : String × String
  links : List (Nat × Bool)
  history : HistoryLevel

/-- Whether the link to each other member is failing. There is one row for each, in node order, and `ok` is true
    exactly while `failing_since` is null: a link with another row, or none, would pass for one that works. -/
private def readLinks (members index : Nat) (rows : Array StrictJson.Value) : Option (List (Nat × Bool)) := do
  let peers := (List.range members).filter (· != index)
  guard (rows.size == peers.length)
  (peers.zip rows.toList).mapM fun (peer, row) => do
    guard ((Json.field row "member").bind Json.nat == some peer)
    let failing ← match ← Json.field row "failing_since" with
      | .null => some false
      | since => (Json.nat since).map fun _ => true
    guard (flag row "ok" == some !failing)
    return (peer, failing)

/-- The health of guardian `index`. Only a routable guardian has the rows of its links. -/
private def readHealth (vault : Sealed) (index : Nat) (answer : StrictJson.Value) : Option Health := do
  let links ← match Json.field answer "peers" with
    | some rows => (Json.items rows).bind (readLinks vault.nodes.length index)
    | none => if vault.routable then none else some []
  let tick ← match ← Json.field answer "last_deadline_tick" with
    | .null => some none
    | tick => (Json.nat tick).map some
  let attempt ← (Json.field answer "setup_attempt").bind Json.text
  guard ((Node.Secret.decodeHex attempt.toUTF8 32).isSome)
  return { serving := ← flag answer "serving", locked := ← flag answer "locked_down", tick, links,
           wallet := ← flag answer "vault_wallet_serving",
           chain := chainSync answer, history := HistoryLevel.read ((Json.field answer "history_used").bind Json.nat) }

private abbrev Answer := Except String StrictJson.Value

private structure Reads where
  index : Nat
  /-- The wall clock when the last health read began: the rest of a poll does not age a heartbeat. -/
  asked : Nat
  health : Except String Health
  pending : Answer
  events : Answer
  /-- When the read of the alerts ended, on the clock that is never set back. -/
  heard : Nat

/-- The results of `act` for all items at once, in their order. -/
private def together (items : List α) (act : α → IO β) : IO (List β) := do
  let jobs ← items.mapM fun item => IO.asTask (act item) .dedicated
  jobs.mapM fun job => do IO.ofExcept (← IO.wait job)

private def healthOf (net : Net) (index : Nat) : BaseIO (Except String Health) := do
  return (← net.read index "/healthz").bind fun answer =>
    (readHealth net.vault index answer).elim (.error "unreadable reply") .ok

/-- The three surfaces of one guardian side by side: one that is not read hides no other, and a dead guardian
    costs the time of one read. -/
private def readGuardian (net : Net) (index : Nat) : IO Reads := do
  let pending ← IO.asTask (net.read index "/pending") .dedicated
  let events ← IO.asTask (do return (← net.read index "/events?since=0", ← IO.monoMsNow)) .dedicated
  let asked ← Coordinator.unixNow
  let health ← healthOf net index
  let (events, heard) ← IO.ofExcept (← IO.wait events)
  return { index, asked, health, pending := ← IO.ofExcept (← IO.wait pending), events, heard }

private def chainReady (health : Except String Health) : Bool := health.toOption.any (·.chain.1 == "ready")

/-- Reads the health of a guardian that answered and is not chain-ready again, until it is or `last` is over. A read
    that fails is repeated like the others: the last one decides. -/
private def recheck (net : Net) (last : Nat) (reads : Reads) : IO Reads := do
  unless reads.health.isOk do return reads
  let mut reads := reads
  while !chainReady reads.health do
    let started ← IO.monoMsNow
    if last < started then break
    reads := { reads with asked := ← Coordinator.unixNow, health := ← healthOf net reads.index }
    let now ← IO.monoMsNow
    if last < started + 1000 then break
    unless chainReady reads.health do IO.sleep (started + 1000 - now).toUInt32
  return reads

/-- The list `name` of an answer. An answer without it is unreadable, not empty. -/
private def listed (answer : Answer) (name : String) : Except String (List StrictJson.Value) := do
  let some items := (Json.field (← answer) name).bind Json.items | throw "unreadable reply"
  return items.toList

/-- Sorted and each once: the order and the repeats of a list are its sender's choice too (`OPR-8`). -/
private def distinct (texts : List String) : List String := (texts.mergeSort (· ≤ ·)).eraseReps

private def lowerHex (text : String) : Bool := (hexDecode text).any (hexEncode · == text)

/-- 32 bytes of lowercase hex. -/
def isHash (text : String) : Bool := text.length == 64 && lowerHex text

private def isOutpoint (text : String) : Bool :=
  match text.splitOn ":" with
  | [txid, vout] => isHash txid && vout.toNat?.any fun n => n < 2 ^ 32 && toString n == vout
  | _ => false

/-- The most events an alert queue holds (`WTC-20`). -/
def queueLimit : Nat := 1024

/-- The alert queue of an `/events` answer in which each defined member is there with a value of its form,
    every kind is one of `API-18`'s and only sealed guardians are named. Any other answer is unreadable as a
    whole: a part of it would pass for the queue. -/
private def readQueue (members : Nat) (answer : Answer) : Option Queue := do
  let body ← answer.toOption
  let cursor ← (Json.field body "cursor").bind Json.nat
  let entries ← (Json.field body "alerts").bind Json.items
  guard (entries.size ≤ queueLimit && entries.size ≤ cursor)
  let queue ← entries.toList.foldlM (init := { cursor, held := entries.size : Queue }) fun queue entry => do
    let text := fun name => (Json.field entry name).bind Json.text
    let kind ← text "kind"
    if kind == "CHANNEL_FRESHNESS_REJECT" then
      let peer ← (Json.field entry "peer_node_id").bind Json.nat
      let count ← (Json.field entry "reject_count").bind Json.nat
      let .number _ ← Json.field entry "skew_secs" | none
      guard (peer < members)
      let seen := ((queue.counts.find? (·.1 == peer)).map (·.2)).getD 0
      return { queue with counts := (peer, max seen count) :: queue.counts.filter (·.1 != peer) }
    guard (["RECOVERY_PATH_SPEND", "UNRECOGNIZED_SPEND"].contains kind)
    let txid ← (text "spend_txid").filter isHash
    let outpoint ← (text "outpoint").filter isOutpoint
    let _ ← (text "script").filter lowerHex
    return { queue with spends := { kind, txid, outpoint } :: queue.spends }
  -- Only a queue that has dropped nothing says that it had no reject of a peer it does not name.
  let clean := if queue.held < cursor then [] else (List.range members).filter fun peer => !queue.counts.any (·.1 == peer)
  return { queue with counts := queue.counts ++ clean.map (·, 0) }

/-- The commitment ids of a `/pending` answer. Anything else in its place makes it unreadable. -/
private def pendingIds (answer : Answer) : Except String (List String) := do
  let ids ← (← listed answer "pending").mapM fun item =>
    match (Json.text item).filter isHash with
    | some id => .ok id
    | none => .error "unreadable reply"
  return distinct ids

/-- The largest number a guardian's answer can put in a report, and the most ids `pending` names
    (`OPR-52`, `OPR-53`). It limits what is displayed, not what a guardian may hold. -/
private def mostShown : Nat := 512

/-- How many commitments a guardian lists. It can list as many as it likes, and write a PIN with the
    number, so none above the limit is repeated (`OPR-8`). -/
private def held (count : Nat) : String := if count ≤ mostShown then toString count else s!"more than {mostShown}"

/-- What an `/events` entry is (`API-18`). A kind outside the closed list is a guardian's own text, so it is
    called unknown and not repeated (`OPR-8`). -/
private def alertKind (entry : StrictJson.Value) : String :=
  (((Json.field entry "kind").bind Json.text).filter
    ["RECOVERY_PATH_SPEND", "UNRECOGNIZED_SPEND", "CHANNEL_FRESHNESS_REJECT"].contains).getD "UNKNOWN"

private def guardian (net : Net) (reads : Reads) (stale : Nat) : Row := Id.run do
  let index := reads.index
  let endpoint := ((item? net.vault.nodes index).bind (·.endpoints[0]?)).getD "?"
  let name := s!"guardian {index} {endpoint}"
  let (pendingText, ids, poisoned, unread) := match pendingIds reads.pending with
    | .ok ids => (s!"pending {held ids.length}", ids, false, false)
    | .error "HTTP 500" => ("pending unreadable: POISONED", [], true, true)
    | .error why => (s!"PENDING UNREAD ({why})", [], false, true)
  -- A surface that was not read is never reported as clean.
  let queue := readQueue net.vault.nodes.length reads.events
  let events := if queue.isSome then [] else match reads.events with
    | .ok _ => ["EVENTS UNREAD (unreadable reply)"]
    | .error why => [s!"EVENTS UNREAD ({why})"]
  let alerts := distinct (((listed reads.events "alerts").toOption.getD []).map alertKind)
  let alerted := if alerts.isEmpty then [] else [s!"ALERTS {alerts}"]
  let health ← match reads.health with
    | .ok health => pure health
    | .error why =>
      let extra := if why == "unreachable" then "" else s!" ({why})"
      let read := (if unread && !poisoned then [] else [pendingText]) ++ alerted ++ [HistoryLevel.unreported.text]
      return {
        index, line := s!"{name}: {", ".intercalate (s!"UNREACHABLE{extra}" :: read)}", live := false, locked := false
        healthy := false, pending := ids, down := some s!"unreachable{extra}"
        pendingRead := !unread, queue, heard := reads.heard }
  let age := health.tick.map (reads.asked - ·)
  let old := age.all (stale < ·)
  -- The guardian chooses its tick, so an age past the limit is not given as a number.
  let beat := match age with
    | some age => if old then s!"heartbeat older than {stale} s STALE"
      else if age ≤ mostShown then s!"heartbeat {age} s ago" else s!"heartbeat older than {mostShown} s"
    | none => "NO HEARTBEAT"
  let failing := (health.links.filter (·.2)).map (·.1)
  let (level, chain) := health.chain
  let parts := [if health.serving then "serving" else "NOT SERVING",
    if health.locked then "LOCKED DOWN" else "not locked down", beat,
    if health.wallet then "descriptor wallet serving" else "VAULT SCAN FALLBACK", chain, health.history.text, pendingText] ++ events ++ alerted ++
    (if failing.isEmpty then [] else [s!"DELIVERY FAILING to members {failing}"])
  let live := health.serving && !unread && !old
  let healthy := live && !health.locked && !unread && events.isEmpty && alerts.isEmpty && failing.isEmpty &&
    health.wallet && level == "ready" && health.history.low
  let down := if poisoned then some "poisoned" else if !health.serving then some "not serving"
    else if old then some (if age.isSome then "stale heartbeat" else "no heartbeat")
    else if unread then some "pending unread"
    else none
  return ⟨index, s!"{name}: {", ".intercalate parts}", live, health.locked, healthy, ids, down,
    queue, !unread, some level, reads.heard, health.links, some health.history⟩

/-- The spending bound `S25.federationSpendBound` proves: with `honest` guardians each
    holding its own window and a spend needing `q` of them, one window releases at most
    `honest * window / q` across the federation. -/
def hotBound (n t extracted window : Nat) : Nat := (n - extracted) * window / (t - extracted)

private def boundLines (vault : Sealed) : List String :=
  let n := vault.nodes.length
  let t := vault.threshold
  let window := vault.vault.hotMaxPerWindow
  [s!"hot bound: each guardian releases at most {window} sat per {vault.vault.hotWindowSecs} s of its own " ++
    s!"window; across the federation one window releases at most {n} x {window} / {t} = {hotBound n t 0 window} sat"] ++
  (List.range t).tail.map fun extracted =>
    s!"hot bound with {extracted} guardian key(s) extracted: at most " ++
    s!"{n - extracted} x {window} / {t - extracted} = {hotBound n t extracted window} sat per window"

/-- One poll of every guardian, the record as it stood after their answers, and the commitments
    pending on any of them that it does not hold. -/
structure Poll where
  rows : List Row
  record : Record.Held
  foreign : List String

/-- What the journal holds (`OPR-54`). A path that names no file is refused: read as an empty
    record it would make every commitment a foreign one, and the remedy for that is final. -/
def journalRows (path : Option String) : Run Record.Held := do
  let some path := path | return {}
  unless ← System.FilePath.pathExists path do
    throw s!"the record {path} does not exist: check --journal. The record of a new desk is an empty file"
  return Record.read (← readText path)

/-- `journal` reads the record. -/
def poll (net : Net) (journal : Run Record.Held) (stale : Nat) : Run Poll := do
  let first ← together (List.range net.vault.nodes.length) (readGuardian net)
  -- A read that starts in the window keeps its normal timeout.
  let last ← together first (recheck net ((← IO.monoMsNow) + 15000))
  let rows := last.map fun reads => guardian net reads stale
  -- A submission writes its id before it sends. Read after the answers, the journal holds each
  -- commitment and each spend of this coordinator that they name.
  let record ← journal
  return ⟨rows, record, distinct ((rows.flatMap (·.pending)).filter (!record.ids.contains ·))⟩

def report (vault : Sealed) (key : Option Node.Secret.Key) (bearers : Nat → Option ByteArray)
    (journal : Option String) (stale : Nat) : Run (String × Bool) := do
  let ⟨rows, record, foreign⟩ ← poll (← Net.open vault key bearers) (journalRows journal) stale
  let n := rows.length
  let t := vault.threshold
  let live := (rows.filter (·.live)).length
  let locked := (rows.filter fun row => row.live && row.locked).length
  let open_ := live - locked
  let quorum := if live < t then
      s!"QUORUM LOST: {live} of {n} guardians can sign and {t} are needed; only Recovery after the timelock moves the coins"
    else if live == t then
      s!"guardians lost {n - live} of {n}: quorum holds with none to spare; one more loss leaves Recovery as the only exit"
    else s!"guardians lost {n - live} of {n}; {live - t} more can be lost before quorum is gone"
  let freeze := if locked == 0 then []
    else if locked ≥ t then [s!"FROZEN: {locked} guardians are locked down; only the Escape leaves the vault"]
    else if open_ ≥ t then
      [s!"PARTIAL FREEZE: {locked} locked down, {open_} not; Hot still has a quorum among those {open_}"]
    else [s!"SPLIT FREEZE: {locked} locked down and {open_} not; no Hot spend has {t} guardians, and the " ++
      s!"Escape has {t} only once the freeze reaches {t - locked} more. Send the freeze again; failing that, " ++
      "Recovery after the timelock is the way out"]
  let pending := if foreign.isEmpty then [] else
    let holders := (rows.filter (·.pending.any (!record.ids.contains ·))).map (·.index)
    [s!"PENDING NOT SUBMITTED HERE: {held foreign.length} at guardians {holders}; `pending` compares them"]
  let low := rows.countP fun row => row.live && !row.locked && row.history.any HistoryLevel.low
  let near := rows.any fun row => row.history.any fun level => level == .nearlyFull || level == .critical
  let history := if near && low < t then ["The vault needs a successor soon."] else []
  let healthy := rows.all (·.healthy) && foreign.isEmpty
  return ("\n".intercalate (rows.map (·.line) ++ [quorum] ++ freeze ++ history ++ pending ++ boundLines vault ++
    [if healthy then "status: ok" else "status: ATTENTION"]), healthy)

/-- `OPR-53`: what each guardian holds, and each commitment against the other guardians and the record.
    An unread guardian agrees with nothing. The record is read after the last answer: a submission writes
    its commitment there before it sends. A guardian can write a PIN into an id, so only an id of the
    record is printed (`OPR-8`). Another gets a name of its own, the same at every guardian. A list longer
    than the limit gives no name, only the other lists do, and no more names are given than the limit. -/
def pending (vault : Sealed) (key : Option Node.Secret.Key) (bearers : Nat → Option ByteArray)
    (journal : String) : Run String := do
  let net ← Net.open vault key bearers
  let answers ← together (List.range vault.nodes.length) fun index =>
    return (index, pendingIds (← net.read index "/pending"))
  let record := (← journalRows (some journal)).ids
  let lists := answers.filterMap (·.2.toOption)
  let known := distinct (lists.flatten.filter record.contains)
  let foreign := (distinct ((lists.filter (·.length ≤ mostShown)).flatten.filter (!record.contains ·))).take mostShown
  let named := known.map (fun id => (id, id)) ++ (foreign.zipIdx 1).map fun (id, n) => (id, s!"unrecognized {n}")
  let nodes := answers.map fun (index, answer) => match answer with
    | .ok ids =>
      let shown := named.filter (ids.contains ·.1)
      s!"node {index}: pending {held ids.length}" ++
        (if shown.length == ids.length then "" else "; not every unrecognized one is shown") ++
        String.join (shown.map ("\n  " ++ ·.2))
    | .error why => s!"node {index}: PENDING UNREAD ({why})"
  let where_ := fun (test : Except String (List String) → Bool) => (answers.filter (test ·.2)).map (·.1)
  let rows := named.map fun (id, name) =>
    let holding := where_ fun answer => answer.toOption.any (·.contains id)
    let unread := where_ (!·.isOk)
    let spread := if holding.length == answers.length then s!"agreed across all {answers.length}"
      else s!"DIVERGENT: at nodes {holding}, not at nodes {where_ fun answer => answer.toOption.any (!·.contains id)}" ++
        if unread.isEmpty then "" else s!", unread at nodes {unread}"
    s!"{name}: {spread}" ++ if record.contains id then "" else "; UNRECOGNIZED: not in this record"
  let advice := if lists.all (·.all record.contains) then [] else
    ["A pending id cannot say which coins it spends: do not guess and do not send a new spend. Freeze with " ++
      "the Duress PIN."]
  return "\n".intercalate (nodes ++ rows ++ advice)

end Operator.Status
