import Operator.Coordinator

/-! One poll of every guardian's read surfaces, and what the answers mean for the vault. -/

namespace Operator.Status

open Verifier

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
  /-- The alert objects its `/events` returned, when that read answered. -/
  alerts : List StrictJson.Value := []
  pendingRead : Bool := false

private def flag (value : StrictJson.Value) (name : String) : Option Bool :=
  match Json.field value name with
  | some (.bool b) => some b
  | _ => none

/-- `API-19`'s chain sync report in words, and whether it needs the operator. Catching up is the
    ordinary state for a moment after each block. -/
private def chainSync (health : StrictJson.Value) : String × Bool :=
  let unread := ("VAULT CHAIN SYNC NOT SERVED: this guardian does not say whether Automatic Escape has its coins", true)
  match Json.field health "vault_chain_sync" with
  | none => unread
  | some sync =>
    let part := (((Json.field sync "percent").bind Json.nat).map fun percent => s!" {percent}%").getD ""
    match (Json.field sync "state").bind Json.text, flag sync "automatic_escape_chain_ready" with
    | some "ready", some true => ("vault coins at the tip", false)
    | some "catching_up", some false => ("vault coins catching up; Automatic Escape waits for them", false)
    | some "scanning", some false => (s!"SCANNING{part}: AUTOMATIC ESCAPE UNAVAILABLE until the scan ends", true)
    | some "stalled", some false => (s!"SCAN STALLED{part}: AUTOMATIC ESCAPE UNAVAILABLE", true)
    | some "never_synced", some false => ("NEVER SYNCED: AUTOMATIC ESCAPE UNAVAILABLE", true)
    | _, _ => ("VAULT CHAIN SYNC UNREADABLE", true)

private def guardian (net : Net) (index now stale : Nat) : BaseIO Row := do
  let endpoint := ((item? net.vault.nodes index).bind (·.endpoints[0]?)).getD "?"
  let name := s!"guardian {index} {endpoint}"
  let health ← match ← net.read index "/healthz" with
    | .ok health => pure health
    | .error "unreachable" => return ⟨index, s!"{name}: UNREACHABLE", false, false, false, [], "unreachable", [], false⟩
    | .error why => return ⟨index, s!"{name}: UNREACHABLE ({why})", false, false, false, [], s!"unreachable ({why})", [], false⟩
  let serving := (flag health "serving").getD false
  let locked := (flag health "locked_down").getD false
  let tick := (Json.field health "last_deadline_tick").bind Json.nat
  let age := tick.map (now - ·)
  let old := age.all (stale < ·)
  let beat := match age with
    | some age => s!"heartbeat {age} s ago" ++ (if old then " STALE" else "")
    | none => "NO HEARTBEAT"
  let failing := (((Json.field health "peers").bind Json.items).getD #[]).toList.filterMap fun peer =>
    if flag peer "ok" == some false then (Json.field peer "member").bind Json.nat else none
  let pending := (← net.read index "/pending").bind fun value =>
    match (Json.field value "pending").bind Json.items with
    | some items => if items.all (fun item => (Json.text item).isSome)
        then .ok (items.toList.filterMap Json.text) else .error "unreadable reply"
    | none => .error "unreadable reply"
  let (pendingText, ids, poisoned, unread) := match pending with
    | .ok ids => (s!"pending {ids.length}", ids, false, false)
    | .error "HTTP 500" => ("pending unreadable: POISONED", [], true, true)
    | .error why => (s!"PENDING UNREAD ({why})", [], false, true)
  -- A surface that was not read is never reported as clean.
  let (entries, events) := match ← net.read index "/events?since=0" with
    | .ok value => ((((Json.field value "alerts").bind Json.items).getD #[]).toList, [])
    | .error why => ([], [s!"EVENTS UNREAD ({why})"])
  let alerts := entries.filterMap fun alert => (Json.field alert "kind").bind Json.text
  let wallet := flag health "vault_wallet_serving"
  let vaultSource := match wallet with
    | some true => "descriptor wallet serving"
    | some false => "VAULT SCAN FALLBACK"
    | none => "VAULT SOURCE UNKNOWN"
  let (chain, unsynced) := chainSync health
  let parts := [if serving then "serving" else "NOT SERVING",
    if locked then "LOCKED DOWN" else "not locked down", beat,
    if flag health "generation_claimed" == some true then "generation claimed" else "GENERATION UNCLAIMED",
    vaultSource, chain, pendingText] ++ events ++
    (if alerts.isEmpty then [] else [s!"ALERTS {alerts}"]) ++
    (if failing.isEmpty then [] else [s!"DELIVERY FAILING to members {failing}"])
  let live := serving && !unread && !old
  let healthy := live && !locked && !unread && events.isEmpty && alerts.isEmpty && failing.isEmpty &&
    wallet == some true && !unsynced
  let down := if poisoned then some "poisoned" else if !serving then some "not serving"
    else if old then some (if age.isSome then "stale heartbeat" else "no heartbeat")
    else if unread then some "pending unread"
    else none
  return ⟨index, s!"{name}: {", ".intercalate parts}", live, locked, healthy, ids, down, entries, !unread⟩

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

/-- One read of every guardian, and the commitments pending on any of them that `journal`
    does not hold. -/
structure Poll where
  rows : List Row
  foreign : List String

def poll (net : Net) (journal : List String) (stale : Nat) : IO Poll := do
  let now ← Coordinator.unixNow
  let rows ← (List.range net.vault.nodes.length).mapM fun index => guardian net index now stale
  return ⟨rows, (rows.flatMap (·.pending)).eraseDups.filter (!journal.contains ·)⟩

def report (vault : Sealed) (key : Option Node.Secret.Key) (bearers : Nat → Option String)
    (journal : List String) (stale : Nat) : Run (String × Bool) := do
  let ⟨rows, foreign⟩ ← poll (← Net.open vault key bearers) journal stale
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
    [s!"PENDING NOT SUBMITTED HERE: {foreign}"]
  let healthy := rows.all (·.healthy) && foreign.isEmpty
  return ("\n".intercalate (rows.map (·.line) ++ [quorum] ++ freeze ++ pending ++ boundLines vault ++
    [if healthy then "status: ok" else "status: ATTENTION"]), healthy)

end Operator.Status
