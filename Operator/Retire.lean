import Operator.Backup
import Std.Data.HashMap

/-! Moving a whole vault. This protocol version has three routes and no migration
    transaction: the plan states each with its cost before the first request, checks a
    successor vault against this one, and writes the audit record. -/

namespace Operator.Retire

open Verifier

/-- Every key of the vault itself with its name. -/
def keys (vault : Sealed) : List (String × String) :=
  let several := fun (name : String) (keys : List String) => keys.zipIdx.map fun (key, index) => (s!"{name} {index}", key)
  [("user key", vault.vault.template.userKey), ("coordinator key", vault.manifest.coordinatorAuthPubkey)] ++
  several "recovery key" vault.vault.template.recoveryKeys ++
  several "signing key of guardian" (vault.nodes.map (·.signingPubkey)) ++
  several "channel key of guardian" (vault.nodes.map (·.channelPubkey))

/-- A Hot wallet or the escape wallet of a vault. -/
structure Wallet where
  /-- `Hot` or `escape`. -/
  kind : String
  name : String
  descriptor : String
  /-- The keys as the descriptor writes them. -/
  expressions : List String
  /-- The keys that its addresses use, on every branch at every index that the vault allows. A key above the
      last step signs nothing. -/
  keys : List String

private def addressKeys (output : DescriptorGrammar.Output) (last : Nat) (key : DescriptorGrammar.Key) :
    Option (List String) := do
  unless key.isExtended do return [key.material]
  let root ← decodeExtendedPublicKey key.material
  let branches ← (List.range (key.multipathLength.getD 1)).mapM fun branch => do
    let parent ← (root.derivePath (← (DestinationScript.Path.mk output branch).steps key)).toOption
    if key.wildcard == .none then return [hexEncode parent.key]
    (List.range (min last (2 ^ 31 - 1) + 1)).filterMapM fun index =>
      match parent.deriveChild index.toUInt32 with
      | .ok child => some (some (hexEncode child.key))
      | .error .notDerivable => some none
      | .error _ => none
  return branches.flatten

/-- The Hot wallets and the escape wallet of a vault. -/
def wallets (vault : Sealed) : Run (List Wallet) := do
  let hot := vault.manifest.hotAllowlist.toList.zipIdx.map fun (descriptor, index) => ("Hot", s!"Hot wallet {index}", descriptor)
  (hot ++ [("escape", "escape wallet", vault.vault.escapeDescriptor)]).mapM fun (kind, name, descriptor) => do
    let unread := s!"the keys of the {name} in {vault.directory} cannot be derived"
    let output := (← need (DescriptorGrammar.parse descriptor).toOption unread).output
    let own := output.keys.foldl (fun own key => if own.any (·.spelling == key.spelling) then own else own ++ [key]) []
    let keys ← need (own.mapM (addressKeys output vault.vault.maxDerivationIndex)) unread
    return { kind, name, descriptor, expressions := own.map (·.spelling), keys := keys.flatten }

/-- `OPS-59` steps 1 and 4: the set verifies as a whole, and it is refused with a shorter timelock, a smaller
    federation, another network or any key that the predecessor uses, whatever for. The same Hot wallet or the
    same escape wallet may come back in its own place, and that is said. -/
def successor (old : Sealed) (directory : String) : Run (Sealed × String) := do
  let (new, _) ← Backup.publicSet directory none
  unless new.vault.network == old.vault.network do
    throw s!"the successor is on network {new.vault.network}, this vault on {old.vault.network}"
  if new.vault.walletId == old.vault.walletId then throw "the successor is this vault"
  unless new.lock ≥ old.lock do
    throw s!"the successor's recovery timelock {new.lock} is shorter than this vault's {old.lock}"
  unless new.nodes.length ≥ old.nodes.length && new.threshold ≥ old.threshold do
    throw (s!"the successor's federation is {new.threshold}-of-{new.nodes.length}, smaller than this vault's " ++
      s!"{old.threshold}-of-{old.nodes.length}")
  let (before, after) := (← wallets old, ← wallets new)
  -- Each key with the name of its use, and the wallet's kind and descriptor where it is a wallet's.
  let held := fun (vault : Sealed) (wallets : List Wallet) =>
    (keys vault).map (fun (name, key) => (key, name, none)) ++ wallets.flatMap fun wallet =>
      wallet.keys.map fun key => (key, s!"{wallet.name} key", some (wallet.kind, wallet.descriptor))
  let known := (held old before).foldl (init := (∅ : Std.HashMap String (List (String × Option (String × String)))))
    fun known (key, use) => known.insert key (known.getD key [] ++ [use])
  for (key, name, wallet) in held new after do
    let uses := known.getD key []
    -- Two wallets of a vault can share a key, so one that stays is enough. A key of the vault itself never stays.
    let stays := uses.any fun (_, was) => was.isSome && was == wallet
    if let some (was, _) := uses.find? fun (_, was) => was.isNone || !stays then
      throw s!"the successor's {name} is this vault's {was}: a successor reuses no key"
  let same := after.filter fun wallet => before.any fun was => (was.kind, was.descriptor) == (wallet.kind, wallet.descriptor)
  return (new, s!"successor {hexEncode new.vault.walletId}: timelock {new.lock} is not shorter, " ++
    s!"{new.threshold}-of-{new.nodes.length} is not smaller, and none of its {(keys new).length} keys appears in this vault" ++
    if same.isEmpty then ", nor does a key of its Hot and escape wallets"
    else s!". The keys of its {" and ".intercalate (same.map (·.name))} are not compared: this vault has the same wallet")

private def identity (vault : Sealed) : String :=
  Json.object [("wallet_id", Json.quote (hexEncode vault.vault.walletId)),
    ("manifest_hash", Json.quote (hexEncode vault.vault.manifestHash)),
    ("network", Json.quote vault.vault.network), ("descriptor", Json.quote vault.manifest.vaultDescriptor)] "  "

private def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- The routes of `OPS-30` with their limits. `retire plan` and `rotate plan` state them. A vault with an empty
    Hot allowlist (`POL-17`) has only the last one, because a sweep is the Escape of a Hot spend. -/
def routes (vault : Sealed) (balance : Option Nat) : List String :=
  let v := vault.vault
  let n := vault.nodes.length
  let t := vault.threshold
  let wait := lockSecs vault.lock
  let hot := vault.manifest.hotAllowlist.size
  let hotCost := match balance with
    | some funds =>
      -- A spend counts against `t` guardians' windows, so one window releases `n * window / t`.
      let windows := ceilDiv funds (n * v.hotMaxPerWindow / t)
      s!"   {funds} sat needs {ceilDiv funds v.hotMaxPerTx} spend(s) or more over {windows} window(s) or more: " ++
        s!"at least {(windows - 1) * v.hotWindowSecs} s, plus the hold of each spend and its fee"
    | none => "   give --balance SATS for the number of spends and the time"
  let recovery := if hot == 0 then 1 else 3
  let ways := if hot == 0 then
      ["No Hot spend exists in this vault, because its Hot allowlist is empty. So no sweep exists either: a sweep",
        "is the Escape of a Hot spend."]
    else [
      s!"1. Hot spends within the sealed budget. Each needs the Normal PIN and {t} guardians that are not locked down,",
      s!"   pays only the {hot} sealed Hot destination(s), and is capped at {v.hotMaxPerTx} sat a spend",
      s!"   and {v.hotMaxPerWindow} sat per {v.hotWindowSecs} s on each guardian. The vault stays alive.",
      hotCost,
      s!"2. The Escape: every coin at once to the sealed escape wallet. It needs the Duress PIN and {t} live",
      s!"   guardians, delivers at least {v.escapeCoveragePct}% of each spent coin, and is terminal: every guardian",
      "   locks down for good. Cost: the Escape fee, the federation itself, and a new ceremony for",
      "   whatever comes next."]
  "Routes that exist for this vault (protocol revision 5 has no migration transaction):" :: ways ++ [
    s!"{recovery}. Recovery: two of the three cold recovery keys and no guardian. Each coin can move {wait} s",
    s!"   ({wait / 86400} days) of median time past after it confirmed. Cost: the wait, the fee, and a public",
    "   spend that every guardian reports as a recovery-path spend.",
    "No route moves the whole vault and leaves it in use.",
    s!"Below {t} guardians that can sign, route {recovery} is the only one left: with {n} guardians, the vault survives",
    s!"{n - t} losses. A guardian that stops takes its key with it. A replacement cannot endorse this vault."]

def plan (vault : Sealed) (balance : Option Nat) (next : Option String) (record : Option String) :
    Run String := do
  let v := vault.vault
  let n := vault.nodes.length
  let t := vault.threshold
  let checked ← next.mapM (successor vault)
  let routes := routes vault balance
  let checkLine := match checked with
    | some (_, line) => [line]
    | none => ["no successor given: --successor DIR checks one against this vault before any coin moves"]
  if let some path := record then
    if (← (System.FilePath.symlinkMetadata path).toBaseIO) matches .ok _ then
      throw s!"{path} exists already: an audit record is never replaced"
    let stamp ← Coordinator.unixNow
    let text := Json.object [("record", Json.quote "retire-plan"), ("written_at", toString stamp),
      ("predecessor", identity vault),
      ("successor", (checked.map (identity ·.1)).getD "null"),
      ("successor_check", Json.quote ((checked.map (·.2)).getD "not run")),
      ("balance_sat", (balance.map toString).getD "null"),
      ("routes", Json.array (((if vault.manifest.hotAllowlist.isEmpty then [] else ["hot-within-budget", "escape-terminal"]) ++
        ["recovery-after-timelock"]).map Json.quote)),
      ("hot_max_per_tx", toString v.hotMaxPerTx), ("hot_max_per_window", toString v.hotMaxPerWindow),
      ("hot_window_secs", toString v.hotWindowSecs), ("recovery_wait_secs", toString (lockSecs vault.lock)),
      ("threshold", toString t), ("guardians", toString n)] ++ "\n"
    writeNew path text
  return "\n".intercalate (routes ++ checkLine ++
    (record.map fun path => s!"audit record written to {path}").toList)

end Operator.Retire
