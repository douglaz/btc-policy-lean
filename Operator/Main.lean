import Operator.Ceremony
import Operator.Recovery
import Operator.EscapeWallet
import Operator.Watch
import Operator.Retire
import Operator.TestSign

namespace Operator.Main

/-- The subcommands after `--help`, one usage line each. -/
private def modes : String :=
  "\n       btc-policy-operator ceremony assemble --spec FILE --out DIR [--allow-shared-parent]" ++
  "\n       btc-policy-operator ceremony seal --assembly DIR [--allow-shared-parent]" ++
  "\n       btc-policy-operator key new --out FILE" ++
  "\n       btc-policy-operator spend plan --sealed DIR --core HOST:PORT --core-auth FILE --amount SATS" ++
  "\n           --fee SATS --escape-fee SATS --out DIR [--coin TXID:VOUT]... [--hot-index N] [--escape-index N]" ++
  "\n       btc-policy-operator spend submit --sealed DIR --key FILE --hot FILE --escape FILE [--save FILE]" ++
  "\n       btc-policy-operator refresh plan --sealed DIR --core HOST:PORT --core-auth FILE --fee SATS --out DIR" ++
  "\n       btc-policy-operator refresh submit --sealed DIR --key FILE --psbt FILE" ++
  "\n       btc-policy-operator freeze --sealed DIR --key FILE --request FILE" ++
  "\n       btc-policy-operator test-sign --sealed DIR --key FILE --psbt FILE..." ++
  "\n       btc-policy-operator recover plan --sealed DIR --core HOST:PORT --core-auth FILE --to ADDRESS" ++
  "\n           --fee SATS --out FILE [--coin TXID:VOUT]..." ++
  "\n       btc-policy-operator recover finalize --sealed DIR --core HOST:PORT --core-auth FILE --psbt FILE" ++
  "\n           [--out FILE] [--broadcast yes]" ++
  "\n       btc-policy-operator escape-wallet init --out DIR" ++
  "\n       btc-policy-operator escape-wallet serve --sealed DIR --credential FILE --core HOST:PORT" ++
  "\n           --core-auth FILE --wallet NAME --package-feerate SAT_PER_VB --max-child-fee SATS" ++
  "\n           [--tls-seed FILE] [--listen HOST:PORT] [--connections N]" ++
  "\n       btc-policy-operator status --sealed DIR [--key FILE] [--bearers FILE] [--journal FILE]" ++
  "\n           [--stale-secs N]" ++
  "\n       btc-policy-operator watch --sealed DIR [--key FILE] [--bearers FILE] [--journal FILE]" ++
  "\n           [--interval SECS] [--once | --count N] [--log FILE] [--on-alert PROGRAM] [--stale-secs N]" ++
  "\n           [--burst N] [--burst-secs SECS] [--hook-secs SECS]" ++
  "\n       btc-policy-operator backup challenge --sealed DIR --out FILE" ++
  "\n       btc-policy-operator backup verify DIR [--expect-generation HASH] [--cold-proof FILE]" ++
  "\n           [--max-age-secs N] [--core HOST:PORT --core-auth FILE --escape-wallet NAME]" ++
  "\n       btc-policy-operator retire plan --sealed DIR [--balance SATS] [--successor DIR] [--record FILE]" ++
  "\n       The submitting commands take [--node N] [--valid-secs N] [--journal FILE]; spend submit and" ++
  "\n       freeze read the PIN from standard input. status exits 3 when something needs attention," ++
  "\n       watch exits 3 when it raised an alert, and backup verify exits 3 when a check was not run."

def usage : String := "Usage: btc-policy-operator --help" ++ modes

/-- What every submitting command opens: the sealed set, the coordinator key, the first
    member to try and the request lifetime. -/
private def coordinatorKey (vault : Sealed) (path : String) : Run Node.Secret.Key := do
  let key ← loadKey path "the coordinator key"
  let some point ← Node.Secret.publicKey key | throw "the coordinator key has no public key"
  unless Verifier.hexEncode point == vault.manifest.coordinatorAuthPubkey do
    throw "the key is not this vault's coordinator auth key"
  return key

private def submitting (args : Args) : Run (Sealed × Node.Secret.Key × Coordinator.Route) := do
  let vault ← Sealed.load (← args.one "sealed")
  return (vault, ← coordinatorKey vault (← args.one "key"),
    { first := (← args.optNat "node").getD 0
      validSecs := ← args.optNat "valid-secs", journal := ← args.opt "journal" })

/-- `status` and `watch` read with the coordinator key's certificate, or with the bearer
    credentials of a file that holds one `INDEX HEX` line per guardian. Loopback guardians need
    neither. -/
private def reader (args : Args) : Run (Sealed × Option Node.Secret.Key × (Nat → Option String)) := do
  let vault ← Sealed.load (← args.one "sealed")
  let key ← (← args.opt "key").mapM (coordinatorKey vault)
  let rows := fun (text : Option String) => ((text.getD "").splitOn "\n").filter (· != "")
  let bearers := (rows (← (← args.opt "bearers").mapM readText)).filterMap fun line =>
    match line.splitOn " " with
    | [index, credential] => index.toNat?.map (·, credential)
    | _ => none
  return (vault, key, fun index => (bearers.find? (·.1 == index)).map (·.2))

private def status (args : Args) : Run (String × Bool) := do
  args.only 1 ["sealed", "key", "bearers", "journal", "stale-secs"]
  let (vault, key, bearers) ← reader args
  -- A journal no submission has written yet is an empty one.
  let journal ← (← args.opt "journal").mapM fun (path : String) => do
    if ← System.FilePath.pathExists path then readText path else pure ""
  Status.report vault key bearers (((journal.getD "").splitOn "\n").filter (· != ""))
    ((← args.optNat "stale-secs").getD 60)

private def watch (args : Args) : Run (String × Bool) := do
  args.only 1 ["sealed", "key", "bearers", "journal", "stale-secs", "interval", "once", "count", "log", "on-alert",
    "burst", "burst-secs", "hook-secs"]
  let once := (args.all "once").length
  let count ← args.optNat "count"
  if once > 1 then throw "--once given more than once"
  if once == 1 && count.isSome then throw "--once and --count exclude each other"
  if count == some 0 then throw "--count must be at least 1"
  let (vault, key, bearers) ← reader args
  let number := fun (name : String) (default : Nat) => return (← args.optNat name).getD default
  Watch.run vault key bearers {
    interval := ← number "interval" 30, count := if once == 1 then some 1 else count,
    stale := ← number "stale-secs" 60, burst := ← number "burst" 3, burstSecs := ← number "burst-secs" 300,
    log := ← args.opt "log", hook := ← args.opt "on-alert", hookSecs := ← number "hook-secs" 10,
    journal := ← args.opt "journal" }

/-- `OPS-26`: Recovery needs the descriptor backup. Its `vault_descriptor` and `network` must be
    the sealed set's before Bitcoin Core is contacted (`OPS-23`). A set sealed before the current
    integer, nesting and size limits still recovers (`OPR-12`, `OPR-74`). -/
private def recoverySet (args : Args) : Run Sealed := do
  let vault ← Sealed.load (← args.one "sealed") (cold := true)
  let _ ← vault.descriptorBackup (cold := true)
  return vault

private def backupVerify (args : Args) : Run (String × Bool) := do
  args.only 3 ["expect-generation", "cold-proof", "max-age-secs", "core", "core-auth", "escape-wallet"]
  let directory ← need (item? args.words 2) "backup verify needs the backup folder"
  let escape ← (← args.opt "escape-wallet").mapM fun name => return (← Core.open args, name)
  Backup.verify directory (← args.opt "expect-generation") (← args.opt "cold-proof")
    ((← args.optNat "max-age-secs").getD 86400) escape

private def dispatch (args : Args) : Run String := do
  match args.words with
  | ["ceremony", "assemble"] =>
    args.only 2 ["spec", "out", "allow-shared-parent"]
    Ceremony.assemble (← args.one "spec") (← args.one "out") ((← args.opt "allow-shared-parent").isSome)
  | ["ceremony", "seal"] =>
    args.only 2 ["assembly", "allow-shared-parent"]
    Ceremony.sealSet (← args.one "assembly") ((← args.opt "allow-shared-parent").isSome)
  | ["key", "new"] =>
    args.only 2 ["out"]
    newKey (← args.one "out")
  | ["spend", "plan"] =>
    args.only 2 ["sealed", "core", "core-auth", "coin", "amount", "fee", "escape-fee", "out", "hot-index", "escape-index"]
    let vault ← Sealed.load (← args.one "sealed")
    -- The scan can take hours, so every option is read before it.
    let index := fun name => return (← args.optNat name).getD 0
    let (amount, fee, escapeFee) := (← args.nat "amount", ← args.nat "fee", ← args.nat "escape-fee")
    let (hotIndex, escapeIndex, out) := (← index "hot-index", ← index "escape-index", ← args.one "out")
    let coins := (← (← Core.open args).chosen vault args).2.map (·.coin)
    Coordinator.planSpend vault coins amount fee escapeFee hotIndex escapeIndex out
  | ["refresh", "plan"] =>
    args.only 2 ["sealed", "core", "core-auth", "coin", "fee", "out"]
    let vault ← Sealed.load (← args.one "sealed")
    let (fee, out) := (← args.nat "fee", ← args.one "out")
    let coins := (← (← Core.open args).chosen vault args).2.map (·.coin)
    Coordinator.planRefresh vault coins fee out
  | ["test-sign"] =>
    args.only 1 ["sealed", "key", "psbt"]
    TestSign.run (← Sealed.load (← args.one "sealed")) (← args.one "key") (args.all "psbt")
  | ["spend", "submit"] =>
    args.only 2 ["sealed", "key", "hot", "escape", "save", "node", "valid-secs", "journal"]
    let (vault, key, route) ← submitting args
    Coordinator.submitSpend vault key (← args.one "hot") (← args.one "escape") (← args.opt "save") route
  | ["refresh", "submit"] =>
    args.only 2 ["sealed", "key", "psbt", "node", "valid-secs", "journal"]
    let (vault, key, route) ← submitting args
    Coordinator.submitRefresh vault key (← args.one "psbt") route
  | ["freeze"] =>
    args.only 1 ["sealed", "key", "request", "node", "valid-secs", "journal"]
    let (vault, key, route) ← submitting args
    Coordinator.freeze vault key (← args.one "request") route
  | ["recover", "plan"] =>
    args.only 2 ["sealed", "core", "core-auth", "coin", "to", "fee", "out"]
    let vault ← recoverySet args
    Recovery.plan vault (← Core.open args) args (← args.one "to") (← args.nat "fee") (← args.one "out")
  | ["recover", "finalize"] =>
    args.only 2 ["sealed", "core", "core-auth", "psbt", "out", "broadcast"]
    let vault ← recoverySet args
    Recovery.finalize vault (← Core.open args) (← args.one "psbt") (← args.opt "out")
      ((← args.opt "broadcast") == some "yes")
  | ["escape-wallet", "init"] =>
    args.only 2 ["out"]
    EscapeWallet.init (← args.one "out")
  | ["escape-wallet", "serve"] =>
    args.only 2 ["sealed", "credential", "core", "core-auth", "wallet", "package-feerate", "max-child-fee",
      "tls-seed", "listen", "connections"]
    EscapeWallet.serve (← Sealed.load (← args.one "sealed")) (← Core.open args) (← args.one "wallet")
      (← args.one "credential") (← args.opt "tls-seed") (← args.opt "listen") (← args.nat "package-feerate")
      (← args.nat "max-child-fee") (← args.optNat "connections")
  | ["backup", "challenge"] =>
    args.only 2 ["sealed", "out"]
    Backup.challenge (← Sealed.load (← args.one "sealed")) (← args.one "out")
  | ["retire", "plan"] =>
    args.only 2 ["sealed", "balance", "successor", "record"]
    Retire.plan (← Sealed.load (← args.one "sealed")) (← args.optNat "balance")
      (← (← args.opt "successor").mapM Sealed.load) (← args.opt "record")
  | _ => throw ""

def run (arguments : List String) : IO UInt32 := do
  if arguments == ["--help"] then
    IO.println usage
    return 0
  -- The kit reads keys and PINs: like the node, it leaves no core dump behind.
  Node.Secret.abortOnPanic
  unless ← Node.Secret.hardenProcess do
    IO.eprintln "refused: process hardening failed"
    return 1
  let switches := if arguments.head? == some "watch" then ["once"]
    else if arguments.head? == some "ceremony" then ["allow-shared-parent"] else []
  let some args := Args.parseWith switches arguments
    | IO.eprintln usage; return 2
  let reporting := match args.words with
    | ["status"] => some (status args)
    | ["watch"] => some (watch args)
    | "backup" :: "verify" :: _ => some (backupVerify args)
    | _ => none
  match reporting with
  | some reporting =>
    match ← reporting.run with
    | .ok (report, healthy) =>
      IO.println report
      return if healthy then 0 else 3
    | .error reason =>
      IO.eprintln s!"refused: {reason}"
      return 1
  | none =>
    match ← (dispatch args).run with
    | .ok text =>
      IO.println text
      return 0
    | .error "" =>
      IO.eprintln usage
      return 2
    | .error reason =>
      IO.eprintln s!"refused: {reason}"
      return 1

end Operator.Main

def main (args : List String) : IO UInt32 := Operator.Main.run args
