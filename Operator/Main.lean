import Operator.Ceremony
import Operator.Plan
import Operator.Funding
import Operator.EscapeWallet
import Operator.Watch
import Operator.Rotate
import Operator.TestSign

namespace Operator.Main

/-- The subcommands after `--help`, one usage line each. -/
private def modes : String :=
  "\n       btc-policy-operator ceremony assemble --spec FILE --out DIR [--allow-shared-parent]" ++
  "\n       btc-policy-operator ceremony seal --assembly DIR [--allow-shared-parent]" ++
  "\n       btc-policy-operator key new --out FILE" ++
  "\n       btc-policy-operator spend plan --sealed DIR --core HOST:PORT --core-auth FILE" ++
  "\n           --destination ADDRESS --amount SATS --out NEW_DIR" ++
  "\n       btc-policy-operator spend submit --sealed DIR --key FILE --hot FILE --escape FILE" ++
  "\n           SUBMITTING --valid-secs N [--save NEW_FILE]" ++
  "\n       btc-policy-operator refresh plan --sealed DIR --core HOST:PORT --core-auth FILE --out NEW_DIR" ++
  "\n       btc-policy-operator refresh submit --sealed DIR --key FILE --psbt FILE... SUBMITTING --valid-secs N" ++
  "\n       btc-policy-operator freeze --sealed DIR --key FILE --request FILE SUBMITTING" ++
  "\n       btc-policy-operator test-sign --sealed DIR --key FILE --psbt FILE..." ++
  "\n       btc-policy-operator recover plan (--sealed DIR | --backup FILE [--wallet-policy FILE])" ++
  "\n           --core HOST:PORT --core-auth FILE --to ADDRESS --out NEW_FILE [--coin TXID:VOUT]... [--fee SATS]" ++
  "\n       btc-policy-operator recover finalize (--sealed DIR | --backup FILE) --core HOST:PORT" ++
  "\n           --core-auth FILE --psbt FILE --out NEW_FILE [--broadcast yes]" ++
  "\n       btc-policy-operator escape-wallet init --out DIR" ++
  "\n       btc-policy-operator escape-wallet serve --sealed DIR --credential FILE --core HOST:PORT" ++
  "\n           --core-auth FILE --wallet NAME --package-feerate SAT_PER_VB --max-child-fee SATS" ++
  "\n           [--tls-seed FILE] [--listen HOST:PORT] [--connections N]" ++
  "\n       btc-policy-operator status --sealed DIR [--key FILE] [--bearers FILE] [--journal FILE]" ++
  "\n           [--stale-secs N]" ++
  "\n       btc-policy-operator pending --sealed DIR --journal FILE [--key FILE] [--bearers FILE]" ++
  "\n       btc-policy-operator watch --sealed DIR [--key FILE] [--bearers FILE] [--journal FILE]" ++
  "\n           [--interval SECS] [--once | --count N] [--log FILE] [--on-alert PROGRAM] [--stale-secs N]" ++
  "\n           [--burst N] [--burst-secs SECS] [--hook-secs SECS]" ++
  "\n       btc-policy-operator backup challenge --sealed DIR --out FILE [--escape-out FILE]" ++
  "\n       btc-policy-operator backup verify DIR [--expect-generation HASH] [--cold-proof FILE]" ++
  "\n           [--escape-proof FILE] [--max-age-secs N]" ++
  "\n       btc-policy-operator retire plan --sealed DIR [--balance SATS] [--successor DIR] [--record FILE]" ++
  "\n       btc-policy-operator rotate plan --sealed DIR --trigger TRIGGER --record FILE --core HOST:PORT" ++
  "\n           --core-auth FILE [--successor DIR] [--sweep NEW_DIR]" ++
  "\n       btc-policy-operator rotate sweep --sealed DIR --record FILE --key FILE --hot FILE --escape FILE" ++
  "\n           SUBMITTING --valid-secs N" ++
  "\n       btc-policy-operator rotate complete --sealed DIR --record FILE --core HOST:PORT --core-auth FILE" ++
  "\n           [--journal FILE] [--request COMMITMENT_ID] [--successor DIR]" ++
  "\n       btc-policy-operator receive --sealed DIR [--retire]" ++
  "\n       btc-policy-operator balance (--sealed DIR | --backup FILE) --core HOST:PORT --core-auth FILE" ++
  "\n       SUBMITTING is --core HOST:PORT --core-auth FILE --journal FILE --watch-grace-secs N [--node N]." ++
  "\n       Give --watch-grace-secs at least the guardians' longest combine_slack_secs and 60 more." ++
  "\n       ceremony assemble shows the recovery timelock and writes nothing before you type the line that it names." ++
  s!"\n       TRIGGER is {", ".intercalate (Rotate.triggers.map (·.1))}." ++
  "\n       spend submit, freeze and rotate sweep show the spend, take the word SPEND and then the PIN from standard input." ++
  "\n       A submitting command exits 0 only when your own Bitcoin Core showed the transaction. One guardian" ++
  "\n       endpoint that answers slowly can use up the time of the ones after it. A pending id cannot say which" ++
  "\n       coins it spends: do not guess; the remedy is a freeze with the Duress PIN." ++
  "\n       status, pending and watch refuse a --journal that does not exist: a new desk's is an empty file." ++
  "\n       watch with --journal FILE keeps the alerts it has told in FILE.<16 characters of the manifest hash>.watch, so" ++
  "\n       that a later run tells only new ones. Without --journal every run tells again what the guardians still list." ++
  "\n       status exits 3 when something needs attention," ++
  "\n       watch exits 3 when it raised an alert and 1 when neither standard output nor --log took a line of it," ++
  "\n       or when it raised none and standard output did not take its last line." ++
  "\n       backup verify exits 3 when a check was not run." ++
  "\n       receive prints the vault's one deposit address. It has no index: every deposit reuses this address." ++
  "\n       Before the first mainnet deposit compare it with deriveaddresses of an offline Bitcoin Core." ++
  "\n       receive --retire marks the address as no longer to be used, in the file" ++
  "\n       DIR.<16 characters of the wallet id>.retired beside the folder itself. After that receive refuses to print it." ++
  "\n       balance lists the confirmed coins. Its total is a confirmed-chain total, never available-to-spend" ++
  "\n       value: a confirmed coin whose vault spend is in the mempool keeps counting until that spend confirms."

def usage : String := "Usage: btc-policy-operator --help" ++ modes

/-- The end of the help of every incident command (`OPR-76`). -/
private def coerced : String :=
  "\n\nIf you were coerced, follow this order (OPS-11 to OPS-16). First cut the power of the coordinator.\n" ++
  "Do nothing while you may still be captive. Once you are safe, verify Lockdown with /healthz of every\n" ++
  "guardian and with nothing else. Do not send anything through a relay that may be hostile."

/-- The coordinator key, which must be this vault's. -/
private def coordinatorKey (vault : Sealed) (path : String) : Run Node.Secret.Key := do
  let key ← loadKey path "the coordinator key"
  let some point ← Node.Secret.publicKey key | throw "the coordinator key has no public key"
  unless Verifier.hexEncode point == vault.manifest.coordinatorAuthPubkey do
    throw "the key is not this vault's coordinator auth key"
  return key

/-- What every submitting command is given. Everything here is refused before a secret is opened
    (`OPR-42`); `ttl` is how long the request lives, where the command takes it. A freeze takes none, and
    goes out also while the desk's Bitcoin Core is down: Core deletes its cookie file when it stops. The
    watch reads the file for each poll and counts one it cannot read as no answer (`OPR-51`). -/
private def submitting (args : Args) (ttl : Bool := true) : Run (Sealed × Coordinator.Route × Nat) := do
  let positive := fun name => do
    let value ← args.nat name
    unless 0 < value do misuse s!"--{name} must be at least 1"
    return value
  let validSecs ← if ttl then positive "valid-secs" else pure 0
  let graceSecs ← positive "watch-grace-secs"
  unless validSecs + graceSecs < 2 ^ 64 do misuse "--valid-secs and --watch-grace-secs are too large"
  let (key, journal, first) := (← args.one "key", ← args.one "journal", (← args.optNat "node").getD 0)
  let _ ← Core.named args
  if ttl then discard (Core.open args)
  let vault ← Sealed.load (← args.one "sealed")
  unless first < vault.nodes.length do throw s!"--node {first} is no guardian of this vault: they are 0 to {vault.nodes.length - 1}"
  if let some short ← Coordinator.shortGrace vault graceSecs then
    attempt (IO.eprintln short) "nothing was sent: standard error cannot be written"
  return (vault, { key := coordinatorKey vault key, core := Core.open args, journal, first, graceSecs }, validSecs)

/-- The read credentials of a file with one line for each guardian: its index, a space and 64 lowercase
    hexadecimal digits (`OPR-52`). Each is bytes in one array that the caller wipes (`OPR-16`). What is wrong with
    a line is told without the line. The text of the file is wiped here. -/
private def credentials (path : String) (nodes : Nat) : Run (List (Nat × ByteArray)) := do
  let text ← openSecret path 4096 (trim := false)
  let digit := fun (byte : UInt8) => (48 ≤ byte && byte ≤ 57) || (97 ≤ byte && byte ≤ 102)
  try
    let mut found := []
    let mut start := 0
    for stop in [:text.size + 1] do
      if stop == text.size || Node.Secret.byteAt text stop == 10 then
        if start < stop then
          let index := (List.range nodes).find? fun index =>
            let head := s!"{index} ".toUTF8
            stop - start == head.size + 64 &&
              (List.range head.size).all fun i => Node.Secret.byteAt text (start + i) == Node.Secret.byteAt head i
          let some index := index.filter fun index => !found.any (·.1 == index) &&
              (List.range' (stop - 64) 64).all (digit <| Node.Secret.byteAt text ·)
            | throw (s!"{path}: each line is the index of a guardian, a space and 64 lowercase hexadecimal digits, " ++
                "and each guardian has one line at most")
          found := found ++ [(index, stop - 64)]
        start := stop + 1
    return found.map fun (index, digits) => (index, text.extract digits (digits + 64))
  finally Node.Secret.wipe text

/-- `status`, `pending` and `watch` read with the coordinator key's certificate, or with the bearer
    credentials of `--bearers`, which are wiped when `use` ends. Loopback guardians need neither. A record that
    is not there is refused before any guardian is read. `first` runs before the record is opened. -/
private def reading (args : Args) (use : Sealed → Option Node.Secret.Key → (Nat → Option ByteArray) → Run α)
    (first : Sealed → Run Unit := fun _ => pure ()) : Run α := do
  let vault ← Sealed.load (← args.one "sealed")
  first vault
  let _ ← Status.journalRows (← args.opt "journal")
  let key ← (← args.opt "key").mapM (coordinatorKey vault)
  let bearers ← match ← args.opt "bearers" with
    | some path => credentials path vault.nodes.length
    | none => pure []
  try use vault key fun index => (bearers.find? (·.1 == index)).map (·.2)
  finally for (_, credential) in bearers do Node.Secret.wipe credential

private def status (args : Args) : Run (String × Bool) := do
  args.only 1 ["sealed", "key", "bearers", "journal", "stale-secs"]
  let (journal, stale) := (← args.opt "journal", (← args.optNat "stale-secs").getD 60)
  reading args (Status.report · · · journal stale)

private def watch (args : Args) : Run (String × Bool) := do
  args.only 1 ["sealed", "key", "bearers", "journal", "stale-secs", "interval", "once", "count", "log", "on-alert",
    "burst", "burst-secs", "hook-secs"]
  let once := (args.all "once").length
  let count ← args.optNat "count"
  if once > 1 then misuse "--once given more than once"
  if once == 1 && count.isSome then misuse "--once and --count exclude each other"
  if count == some 0 then misuse "--count must be at least 1"
  let (journal, log) := (← args.opt "journal", ← args.opt "log")
  let number := fun (name : String) (default : Nat) => return (← args.optNat name).getD default
  let settings : Watch.Settings := {
    interval := ← number "interval" 30, count := if once == 1 then some 1 else count,
    stale := ← number "stale-secs" 60, burst := ← number "burst" 3, burstSecs := ← number "burst-secs" 300,
    log, hook := ← args.opt "on-alert", hookSecs := ← number "hook-secs" 10, journal }
  -- It writes its own last line: standard output can be gone while the log takes every line.
  return ("", ← reading args (Watch.run · · · settings) (first := (Watch.checkLog · journal log)))

private def backupVerify (args : Args) : Run (String × Bool) := do
  args.only 3 ["expect-generation", "cold-proof", "escape-proof", "max-age-secs"]
  let directory ← (item? args.words 2).getDM (misuse "backup verify needs the backup folder")
  let maxAge := (← args.optNat "max-age-secs").getD 86400
  unless 0 < maxAge && maxAge < 2 ^ 64 do
    misuse "--max-age-secs is a number of seconds from 1 to 18446744073709551615"
  Backup.verify directory (← args.opt "expect-generation") (← args.opt "cold-proof") (← args.opt "escape-proof") maxAge

/-- The commands that send a request, and the end of a rotation. Each is true only when its own Bitcoin Core showed
    the effect. -/
private def submit (args : Args) : Option (Run Bool) :=
  let shared := ["sealed", "key", "core", "core-auth", "journal", "watch-grace-secs", "node"]
  match args.words with
  | ["spend", "submit"] => some do
    args.only 2 (shared ++ ["hot", "escape", "save", "valid-secs"])
    let (vault, route, validSecs) ← submitting args
    Coordinator.submitSpend vault route (← args.one "hot") (← args.one "escape") validSecs (← args.opt "save")
  | ["refresh", "submit"] => some do
    args.only 2 (shared ++ ["psbt", "valid-secs"])
    let (vault, route, validSecs) ← submitting args
    Coordinator.submitRefresh vault route (args.all "psbt") validSecs
  | ["rotate", "sweep"] => some do
    args.only 2 (shared ++ ["record", "hot", "escape", "valid-secs"])
    let (vault, route, validSecs) ← submitting args
    Rotate.sweep vault route args validSecs
  | ["freeze"] => some do
    args.only 1 (shared ++ ["request"])
    let (vault, route, _) ← submitting args (ttl := false)
    Coordinator.freeze vault route (← args.one "request")
  | ["rotate", "complete"] => some (Rotate.complete args)
  | _ => none

/-- What both plans take: the sealed set and its network, with a new folder named and a local backend. -/
private def composing (args : Args) (out : String) : Run (Sealed × Node.Configuration.Network) := do
  let _ ← Core.named args
  Plan.newFolder out
  let vault ← Sealed.load (← args.one "sealed")
  return (vault, ← need (Node.Configuration.readNetwork vault.vault.network).toOption "the sealed set names no known network")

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
    args.only 2 ["sealed", "core", "core-auth", "destination", "amount", "out"]
    -- The scan can take hours, so everything that needs no chain is refused before it.
    let (address, amount, out) := (← args.one "destination", ← args.nat "amount", ← args.one "out")
    let (vault, network) ← composing args out
    let destination ← Plan.destination vault address
    let dust := S25.dustThreshold destination.data.toList
    unless max dust 1 ≤ amount do throw s!"--amount {amount} is below the {dust} sat dust threshold of the destination"
    unless amount ≤ vault.vault.hotMaxPerTx do
      throw s!"--amount {amount} is above hot_max_per_tx {vault.vault.hotMaxPerTx}"
    Plan.writeSpend vault (← Core.open args) network destination amount out
  | ["refresh", "plan"] =>
    args.only 2 ["sealed", "core", "core-auth", "out"]
    let out ← args.one "out"
    let (vault, network) ← composing args out
    Plan.writeRefresh vault (← Core.open args) network out
  | ["test-sign"] =>
    args.only 1 ["sealed", "key", "psbt"]
    TestSign.run (← Sealed.load (← args.one "sealed")) (← args.one "key") (args.all "psbt")
  | ["recover", "plan"] =>
    args.only 2 ["sealed", "backup", "wallet-policy", "core", "core-auth", "coin", "to", "fee", "out"]
    let vault ← Recovery.Cold.load args (composing := true)
    Recovery.plan vault (← Core.open args) (args.all "coin") (← args.one "to") (← args.optNat "fee") (← args.one "out")
  | ["recover", "finalize"] =>
    args.only 2 ["sealed", "backup", "core", "core-auth", "psbt", "out", "broadcast"]
    let broadcast := args.all "broadcast"
    unless broadcast == [] || broadcast == ["yes"] do misuse "--broadcast takes only yes"
    let vault ← Recovery.Cold.load args
    Recovery.finalize vault (← Core.open args) (← args.one "psbt") (← args.one "out") (broadcast == ["yes"])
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
    args.only 2 ["sealed", "out", "escape-out"]
    Backup.challenge (← Sealed.load (← args.one "sealed")) (← args.one "out") (← args.opt "escape-out")
  | ["retire", "plan"] =>
    args.only 2 ["sealed", "balance", "successor", "record"]
    Retire.plan (← Sealed.load (← args.one "sealed")) (← args.optNat "balance")
      (← args.opt "successor") (← args.opt "record")
  | ["rotate", "plan"] => Rotate.plan args
  | ["receive"] =>
    args.only 1 ["sealed", "retire"]
    let retire ← args.opt "retire"
    Funding.receive (← Sealed.load (← args.one "sealed")) retire.isSome
  | ["balance"] =>
    args.only 1 ["sealed", "backup", "core", "core-auth"]
    let _ ← Core.named args
    Funding.balance (← Recovery.Cold.load args (live := true)) (← Core.open args)
  | ["pending"] =>
    args.only 1 ["sealed", "key", "bearers", "journal"]
    let journal ← args.one "journal"
    reading args (Status.pending · · · journal)
  | _ => misuse ""

/-- What a refusal comes to: exit 2 with the usage for a fault in the command line, and otherwise exit 1. -/
private def refusal (reason : String) : IO UInt32 := do
  let some fault := misuse? reason
    | IO.eprintln s!"refused: {reason}"
      return 1
  IO.eprintln (if fault.isEmpty then usage else s!"{fault}\n{usage}")
  return 2

/-- Tells a report and gives the exit status, which is 1 when standard output did not take all of it (`OPR-4`). -/
private def tell (report : String) (status : UInt32) : IO UInt32 := do
  if ← Coordinator.write? IO.getStdout (report ++ "\n") then return status
  IO.eprintln "standard output could not be written: what the command had done stands"
  return 1

def run (arguments : List String) : IO UInt32 := do
  -- Lean puts U+FFFD where an argument is not UTF-8, and a path with it can name another vault's folder.
  if arguments.any (·.contains '�') then
    IO.eprintln usage
    return 2
  if arguments.getLast? == some "--help" then
    return ← tell (usage ++ match arguments.head? with
      | some "spend" => "\n\nWhat a Spend's display does not show:\n" ++ Notice.help
      | some "rotate" => "\n\n" ++ Rotate.help ++ coerced
      | some "freeze" | some "retire" | some "escape-wallet" | some "recover" => coerced
      | _ => "") 0
  -- The kit reads keys and PINs: like the node, it leaves no core dump behind.
  Node.Secret.abortOnPanic
  unless ← Node.Secret.hardenProcess do
    IO.eprintln "refused: process hardening failed"
    return 1
  let switches := if arguments.head? == some "watch" then ["once"]
    else if arguments.head? == some "ceremony" then ["allow-shared-parent"]
    else if arguments.contains "receive" then ["retire"] else []
  let some args := Args.parseWith switches arguments
    | IO.eprintln usage; return 2
  if let some submit := submit args then
    match ← submit.run with
    | .ok observed => return if observed then 0 else 1
    | .error reason => return ← refusal reason
  let reporting := match args.words with
    | ["status"] => some (status args)
    | ["watch"] => some (watch args)
    | "backup" :: "verify" :: _ => some (backupVerify args)
    | _ => none
  match reporting with
  | some reporting =>
    match ← reporting.run with
    | .ok (report, healthy) =>
      let status := if healthy then 0 else 3
      if report.isEmpty then return status else tell report status
    | .error reason => refusal reason
  | none =>
    match ← (dispatch args).run with
    | .ok text => tell text 0
    | .error reason => refusal reason

end Operator.Main

def main (args : List String) : IO UInt32 := Operator.Main.run args
