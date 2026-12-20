import Operator.Backup

/-! Moving a whole vault. This protocol version has three routes and no migration
    transaction: the plan states each with its cost before the first request, checks a
    successor vault against this one, and writes the audit record. -/

namespace Operator.Retire

open Verifier

private def keys (vault : Sealed) : List (String × String) :=
  [("user key", vault.vault.template.userKey), ("coordinator auth key", vault.manifest.coordinatorAuthPubkey)] ++
  vault.vault.template.recoveryKeys.map (("recovery key", ·)) ++
  vault.nodes.flatMap fun node => [("guardian signing key", node.signingPubkey), ("guardian channel key", node.channelPubkey)]

/-- A successor is refused with a shorter timelock, a smaller federation, another network
    or any key the predecessor used. -/
def successorCheck (old new : Sealed) : Run String := do
  unless new.vault.network == old.vault.network do
    throw s!"the successor is on network {new.vault.network}, this vault on {old.vault.network}"
  if new.vault.walletId == old.vault.walletId then throw "the successor is this vault"
  unless new.lock ≥ old.lock do
    throw s!"the successor's recovery timelock {new.lock} is shorter than this vault's {old.lock}"
  unless new.nodes.length ≥ old.nodes.length && new.threshold ≥ old.threshold do
    throw (s!"the successor's federation is {new.threshold}-of-{new.nodes.length}, smaller than this vault's " ++
      s!"{old.threshold}-of-{old.nodes.length}")
  for (role, key) in keys new do
    if let some (was, _) := (keys old).find? (·.2 == key) then
      throw s!"the successor's {role} {key} is this vault's {was}: a successor reuses no key"
  return (s!"successor {hexEncode new.vault.walletId}: timelock {new.lock} is not shorter, " ++
    s!"{new.threshold}-of-{new.nodes.length} is not smaller, and none of its {(keys new).length} keys appears in this vault")

private def identity (vault : Sealed) : String :=
  Json.object [("wallet_id", Json.quote (hexEncode vault.vault.walletId)),
    ("manifest_hash", Json.quote (hexEncode vault.vault.manifestHash)),
    ("network", Json.quote vault.vault.network), ("descriptor", Json.quote vault.manifest.vaultDescriptor)] "  "

private def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def plan (vault : Sealed) (balance : Option Nat) (successor : Option Sealed) (record : Option String) :
    Run String := do
  let v := vault.vault
  let n := vault.nodes.length
  let t := vault.threshold
  let lockSecs := (vault.lock - 0x00400000) * 512
  let hotCost := match balance with
    | some funds =>
      -- A spend counts against `t` guardians' windows, so one window releases `n * window / t`.
      let windows := ceilDiv funds (n * v.hotMaxPerWindow / t)
      s!"   {funds} sat needs {ceilDiv funds v.hotMaxPerTx} spend(s) or more over {windows} window(s) or more: " ++
        s!"at least {(windows - 1) * v.hotWindowSecs} s, plus the hold of each spend and its fee"
    | none => "   give --balance SATS for the number of spends and the time"
  let checked ← successor.mapM (successorCheck vault)
  let routes := [
    "Routes that exist for this vault (protocol revision 5 has no migration transaction):",
    s!"1. Hot spends within the sealed budget. Each needs the Normal PIN and {t} guardians that are not locked down,",
    s!"   pays only the {vault.manifest.hotAllowlist.size} sealed Hot destination(s), and is capped at {v.hotMaxPerTx} sat a spend",
    s!"   and {v.hotMaxPerWindow} sat per {v.hotWindowSecs} s on each guardian. The vault stays alive.",
    hotCost,
    s!"2. The Escape: every coin at once to the sealed escape wallet. It needs the Duress PIN and {t} live",
    s!"   guardians, delivers at least {v.escapeCoveragePct}% of each spent coin, and is terminal: every guardian",
    "   locks down for good. Cost: the Escape fee, the federation itself, and a new ceremony for",
    "   whatever comes next.",
    s!"3. Recovery: two of the three cold recovery keys and no guardian. Each coin can move {lockSecs} s",
    s!"   ({lockSecs / 86400} days) of median time past after it confirmed. Cost: the wait, the fee, and a public",
    "   spend that every guardian reports as a recovery-path spend.",
    s!"Below {t} guardians that can sign, route 3 is the only one left: with {n} guardians, the vault survives",
    s!"{n - t} losses. A guardian that stops does not start again from its own file (exit 123)."]
  let checkLine := match checked with
    | some line => [line]
    | none => ["no successor given: --successor DIR checks one against this vault before any coin moves"]
  if let some path := record then
    let stamp ← Coordinator.unixNow
    let text := Json.object [("record", Json.quote "retire-plan"), ("written_at", toString stamp),
      ("predecessor", identity vault),
      ("successor", (successor.map identity).getD "null"),
      ("successor_check", Json.quote (checked.getD "not run")),
      ("balance_sat", (balance.map toString).getD "null"),
      ("routes", Json.array ["\"hot-within-budget\"", "\"escape-terminal\"", "\"recovery-after-timelock\""]),
      ("hot_max_per_tx", toString v.hotMaxPerTx), ("hot_max_per_window", toString v.hotMaxPerWindow),
      ("hot_window_secs", toString v.hotWindowSecs), ("recovery_wait_secs", toString lockSecs),
      ("threshold", toString t), ("guardians", toString n)] ++ "\n"
    let handle ← attempt (IO.FS.Handle.mk path .writeNew) s!"{path} exists already: an audit record is never replaced"
    attempt (handle.putStr text) s!"cannot write {path}"
  return "\n".intercalate (routes ++ checkLine ++
    (record.map fun path => s!"audit record written to {path}").toList)

end Operator.Retire
