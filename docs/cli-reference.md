# CLI reference

The command-line reference for the three programs this repository builds: arguments,
configuration, exit codes and output formats. To run a vault step by step, use the
[operator guide](operator-guide.md).

| Program | Sections |
| --- | --- |
| All three | [Build and run](#build-and-run) |
| `btc-policy-node` | [Usage](#revision-5-node) · [Configuration and keys](#node-configuration-and-keys) · [Chain backend](#chain-backend) · [Listener](#listener-and-one-shot-startup) · [Startup refusals and exit codes](#startup-refusals) |
| `btc-policy-operator` | [Usage, commands and exit codes](#operator-kit) |
| `btc-policy-verify` | [Validate a signing request](#validate-a-signing-request) · [Report of `verify`](#report) |

## Build and run

To build and install one exact revision, select its full commit ID.

```sh
git clone --no-local --no-checkout https://github.com/douglaz/btc-policy-lean.git
cd btc-policy-lean
COMMIT='paste the full commit ID here'
git checkout --detach "$COMMIT"
nix develop --no-update-lock-file "git+file://$PWD?rev=$COMMIT" --command lake build btc-policy-verify btc-policy-node btc-policy-operator
INSTALL="$HOME/.local"
mkdir -p "$INSTALL/bin"
install -m 0755 .lake/build/bin/btc-policy-verify .lake/build/bin/btc-policy-node .lake/build/bin/btc-policy-operator "$INSTALL/bin"
env -i "$INSTALL/bin/btc-policy-verify" verify /path/to/artifact-directory
env -i "$INSTALL/bin/btc-policy-verify" validate /path/to/artifact-directory /path/to/request.json
```

The installed binaries can run from any working directory, including under `env -i`.
Their library search path contains only Nix store directories. Keep the development shell's
dependencies available in the Nix store while using the installed copies.

The build uses no external Lean package. The local `secp-shim` package under `c/` wraps the
pinned libsecp256k1 and holds the node's wiped native buffers. The node and operator kit also
link the pinned OpenSSL for TLS 1.3. The verifier links libsecp256k1 without OpenSSL.

The verifier checks the five public artifacts of a sealed ceremony, and its `wallet-policy.json` when it has one or its index names one, for mutual consistency
and verifies every channel endorsement under the signing keys in the supplied vault
descriptor. Use a trusted descriptor or wallet ID to identify the ceremony you intended to
verify. It also validates Refresh and Spend requests, where a Spend carries one Escape, and
shows each transaction's fee, outflow and outputs.

## Revision-5 node

```text
btc-policy-node --help
btc-policy-node --endpoint HOST:PORT [--endpoint HOST:PORT ...] --backend IP:PORT
                [--listen-addr IP:PORT] [--escape-credential]
                [--pilot-mainnet] [--allow-weak-kdf]
```

A guardian binds its own port, checks Bitcoin Core and displays its pairing code. It reads
Core's `user:password` on standard input, followed by 64 lowercase hex characters for the
escape operator when `--escape-credential` is set. A terminal suppresses echo. A guardian
outside loopback warns about plaintext Core credentials before sending them.
`--allow-weak-kdf` lowers the PIN hash cost for disposable fixtures. A mainnet configuration
requires `--pilot-mainnet` on the guardian and refuses the test override.

### Node configuration and keys

Setup builds one canonical public configuration for the vault. The endpoint and listen
override, Core address and credentials are host inputs. The configuration contains the
sealed descriptor, manifest hash, policy, members and endpoints, plus timings, the PIN
attempt budget and optional public escape operator values. It has no per-member settings.
The guard at preparation verifies the endorsements, rechecks the configuration and Core,
and hashes both PINs. The public copy is `sealed/configuration.toml`.

`hold_secs` and `duress_delay_secs` default independently to 21600 in the setup input.
With a Hold below the duress delay, `setup` asks for a `yes` of its own before it pairs with a guardian.
The commitment age must be greater than the Hold and at least as large as the Hold plus
combine slack. `combine_slack_secs`, `epsilon_secs` and `delivery_horizon_secs` default to
180, 60 and 60. The default PIN attempt budget is five attempts in 3600 seconds, a
`[0]` backoff schedule and a 900-second lockout. A routable escape operator supplies
a pinned TLS key. An escape operator is available on test networks.

### Startup refusals

Setup takes TLS 1.3 connections on the guardian's own port. The four POST routes
are `/setup/pair`, `/setup/endorse`, `/setup/prepare` and `/setup/start`. The guardian's
display describes refusal checks. A 422 answer carries the fixed reason word from WIR-46.
The ranges for headers and bodies and the authentication order are in the wire contract.
Once the guardian accepts its start, the port serves the vault API. `/healthz` gives
the hash of the accepted `setup_attempt`.

[Setup walkthrough](operator-guide.md#3-set-up-the-vault) · [Node reference](node.md#http-routes)

## Operator kit

`btc-policy-operator --help` prints every command, and `btc-policy-operator spend --help` also what a
Spend's display does not show. An unrecognized command or an argument list the
parser cannot read prints usage on standard error and exits 2. So does, with its reason first, an option that is missing,
unknown, given twice or no number, or a `--core` that is not `127.0.0.1:PORT`, and an argument that is not UTF-8
or that holds the character U+FFFD. A recognized command exits 1 with
`refused: <reason>` on standard error when it refuses an operation. `status` exits 3 when
something needs attention, `watch` exits 3 when it raised an alert and 1 when neither standard output nor
`--log` took a line of it, or when it raised none and standard output did not take its last line, and `backup verify` exits 3 when a check was not run. `spend submit`,
`refresh submit`, `freeze` and `rotate sweep` exit 0 only when the coordinator's own Bitcoin Core showed every transaction, and exit 1 otherwise. `rotate complete` exits 0 once
the end of the rotation is recorded, and 1 when it refuses, or when the coins are gone and neither the chain nor an earlier run shows the Escape. Then
its whole report goes to standard error. A command that cannot write its report exits 1. The display of a submitting command and that success go to
standard output; prompts, warnings and every other report go to standard error.
[What the end means](operator-guide.md#a-hot-spend)

`spend plan`, `refresh plan`, `recover plan`, `recover finalize`, `balance` and the three steps of `rotate` wait for a full UTXO-set scan with
no time limit, print its progress on standard error, and exit 1 on an interrupt during it. The guide gives one flow per section, each step with its command and the output
to expect. [Operator guide](operator-guide.md)

```text
Usage: btc-policy-operator --help
       btc-policy-operator setup --key FILE --out DIR [--input FILE]
           [--read-credential-out FILE] [--allow-shared-parent]
       btc-policy-operator key new --out FILE
       btc-policy-operator spend plan --sealed DIR --core HOST:PORT --core-auth FILE
           --destination ADDRESS --amount SATS --out NEW_DIR
       btc-policy-operator spend submit --sealed DIR --key FILE --hot FILE --escape FILE
           SUBMITTING --valid-secs N [--save NEW_FILE]
       btc-policy-operator refresh plan --sealed DIR --core HOST:PORT --core-auth FILE --out NEW_DIR
       btc-policy-operator refresh submit --sealed DIR --key FILE --psbt FILE... SUBMITTING --valid-secs N
       btc-policy-operator freeze --sealed DIR --key FILE --request FILE SUBMITTING
       btc-policy-operator test-sign --sealed DIR --key FILE --psbt FILE...
       btc-policy-operator recover plan (--sealed DIR | --backup FILE [--wallet-policy FILE])
           --core HOST:PORT --core-auth FILE --to ADDRESS --out NEW_FILE [--coin TXID:VOUT]... [--fee SATS]
       btc-policy-operator recover finalize (--sealed DIR | --backup FILE) --core HOST:PORT
           --core-auth FILE --psbt FILE --out NEW_FILE [--broadcast yes]
       btc-policy-operator escape-wallet init --out DIR
       btc-policy-operator escape-wallet serve --sealed DIR --credential FILE --core HOST:PORT
           --core-auth FILE --wallet NAME --package-feerate SAT_PER_VB --max-child-fee SATS
           [--tls-seed FILE] [--listen HOST:PORT] [--connections N]
       btc-policy-operator status --sealed DIR [--key FILE] [--bearers FILE] [--journal FILE]
           [--stale-secs N]
       btc-policy-operator pending --sealed DIR --journal FILE [--key FILE] [--bearers FILE]
       btc-policy-operator watch --sealed DIR [--key FILE] [--bearers FILE] [--journal FILE]
           [--interval SECS] [--once | --count N] [--log FILE] [--on-alert PROGRAM] [--stale-secs N]
           [--burst N] [--burst-secs SECS] [--hook-secs SECS]
       btc-policy-operator backup challenge --sealed DIR --out FILE [--escape-out FILE]
       btc-policy-operator backup verify DIR [--expect-generation HASH] [--cold-proof FILE]
           [--escape-proof FILE] [--max-age-secs N]
       btc-policy-operator retire plan --sealed DIR [--balance SATS] [--successor DIR] [--record FILE]
       btc-policy-operator rotate plan --sealed DIR --trigger TRIGGER --record FILE --core HOST:PORT
           --core-auth FILE [--successor DIR] [--sweep NEW_DIR]
       btc-policy-operator rotate sweep --sealed DIR --record FILE --key FILE --hot FILE --escape FILE
           SUBMITTING --valid-secs N
       btc-policy-operator rotate complete --sealed DIR --record FILE --core HOST:PORT --core-auth FILE
           [--journal FILE] [--request COMMITMENT_ID] [--successor DIR]
       btc-policy-operator receive --sealed DIR [--retire]
       btc-policy-operator balance (--sealed DIR | --backup FILE) --core HOST:PORT --core-auth FILE
       SUBMITTING is --core HOST:PORT --core-auth FILE --journal FILE --watch-grace-secs N [--node N].
       Give --watch-grace-secs at least the guardians' longest combine_slack_secs and 60 more.
       setup confirms the timelock, then asks for the guardian check-code comparison before reading PINs.
       TRIGGER is duress, compromise, patch, dead-node, key-change, forgotten-pin, lost-recovery-key, full-history.
       spend submit, freeze and rotate sweep show the spend, take the word SPEND and then the PIN from standard input.
       A submitting command exits 0 only when your own Bitcoin Core showed the transaction. One guardian
       endpoint that answers slowly can use up the time of the ones after it. A pending id cannot say which
       coins it spends: do not guess; the remedy is a freeze with the Duress PIN.
       status, pending and watch refuse a --journal that does not exist: a new desk's is an empty file.
       watch with --journal FILE keeps the alerts it has told in FILE.<16 characters of the manifest hash>.watch, so
       that a later run tells only new ones. Without --journal every run tells again what the guardians still list.
       status exits 3 when something needs attention,
       watch exits 3 when it raised an alert and 1 when neither standard output nor --log took a line of it,
       or when it raised none and standard output did not take its last line.
       backup verify exits 3 when a check was not run.
       receive prints the vault's one deposit address. It has no index: every deposit reuses this address.
       Before the first mainnet deposit compare it with deriveaddresses of an offline Bitcoin Core.
       receive --retire marks the address as no longer to be used, in the file
       DIR.<16 characters of the wallet id>.retired beside the folder itself. After that receive refuses to print it.
       balance lists the confirmed coins. Its total is a confirmed-chain total, never available-to-spend
       value: a confirmed coin whose vault spend is in the mempool keeps counting until that spend confirms.
```

| Command | What it does |
| --- | --- |
| `setup` | Pair with the guardians, send the common configuration, collect endorsements, confirm the comparison, take both PINs, publish the sealed set and verify that every guardian serves under the same attempt. [Set up the vault](operator-guide.md#3-set-up-the-vault) |
| `key new` | Make the coordinator's request key, or a throwaway key for the test signer |
| `spend plan`, `spend submit` | Choose the coins, the change, the Escape and the fees of a Hot spend, and write the pair as PSBTs and as a request `btc-policy-verify validate` displays; then display, confirm, record and send the signed pair under a PIN, and watch for the transaction |
| `refresh plan`, `refresh submit` | Move every coin that is old enough back into the vault, in batches of up to 24 in order. A batch that no guardian could release is reported and set aside |
| `freeze` | Send a saved request again, with its own expiry, under the second PIN, which locks the federation down |
| `status` | Poll every guardian and say what the answers mean for the vault |
| `pending` | Show what each guardian holds, where they disagree, and what the record does not hold. [Pending](operator-guide.md#pending) |
| `watch` | Poll on a timer and emit JSON alerts for an unreachable or stale guardian, quorum losses, Lockdown, unavailable Automatic Escape, a failing link between two guardians, a recovery-path or unrecognized spend, lost alerts, a burst of freshness rejects, and a pending commitment the journal does not hold. [Watch](operator-guide.md#watch) |
| `escape-wallet init`, `escape-wallet serve` | Run the escape wallet that pays for a below-floor Escape |
| `recover plan`, `recover finalize` | Move the coins with two cold keys and no guardian, after the timelock, from the sealed set or the descriptor backup alone. Once the command line is good, the plan reports every coin before it refuses anything, and without `--fee` takes the backend's rate. [Recovery](operator-guide.md#8-recovery) |
| `backup challenge`, `backup verify` | Check a backup before the vault is funded |
| `retire plan` | State the routes out of a vault and check a successor |
| `rotate plan`, `rotate sweep`, `rotate complete` | Move from one vault to the next in the order that the trigger asks for: compose the sweep, send it under the second PIN, and end the rotation once the confirmed chain shows it, with one audit record. [Rotate](operator-guide.md#rotate) |
| `receive` | Print the vault's one deposit address, from the sealed set alone, or mark it as retired. [Deposit address](operator-guide.md#the-deposit-address) |
| `balance` | List every confirmed coin with its height and the time until Recovery can move it, and their total, from the sealed set or the descriptor backup alone. [Balance](operator-guide.md#balance) |
| `test-sign` | Sign with a key file on a test network, after validating and displaying the whole group and before rewriting any file. It never signs for `bitcoin` |

With a `wallet-policy.json` in the sealed set, `spend plan`, `refresh plan`, `recover plan` and `backup challenge`
name in each file the keys that sign it, so that a hardware signer finds its own: BIP-174's derivation field of the
user key in every input and in every output to the vault, or of the three recovery keys in every input. They add
nothing else, never a global extended public key, and without the file they add nothing. A file that is not this
vault's wallet policy refuses these four commands and `backup verify`, and no other. They also refuse a file that
`backup-index.json` names and the set lacks. A file that the index does not name, or an index that cannot be read, refuses all but
`recover plan`. `recover plan --backup` reads it
from `--wallet-policy`; leave that flag out if the file is damaged, for a signer that needs no such field.
`spend submit`, `refresh submit` and `recover finalize` compare these fields with nothing, and send none to a guardian.
No command takes a PSBT with a global extended public key, or one whose input the signer finalized: a signer must
return its partial signature alone. [Signing with a device](operator-guide.md#signing-with-a-device)

**What one window can release.** `hot_max_per_window` is a bound on each guardian's own
window, not on the vault. A spend needs `t` guardians and each counts it against its own
window, so the federation as a whole releases at most `n × hot_max_per_window / t` in one
window: five thirds of the configured value for 3-of-5. With `k` guardian keys extracted the
bound is `(n − k) × hot_max_per_window / (t − k)`: twice the value with one key out, three
times with two. `status` prints these numbers for the sealed vault
(`S25.federationSpendBound`).

The [live regtest suites](local-gate.md#live-regtest-suites) and the [pilot kit](../deploy/pilot/README.md)
run these commands with the installed programs.

## Validate a signing request

Run the installed executable with the five-file artifact directory and a request file.

```sh
btc-policy-verify validate /path/to/artifact-directory /path/to/request.json
btc-policy-verify validate --help
```

Validation first verifies the sealed artifacts, then opens the request. Use a regular UTF-8
file up to and including 96 MiB. The executable follows symlinks. The file contains one JSON
object with one arm and exactly the fields shown for that arm. Replace the bracketed values
with the 64-character lowercase wallet ID and canonical standard padded base64 PSBTs.

```json
{"refresh":{"wallet_id":"<wallet-id>","refresh":"<psbt>"}}
```

```json
{"spend":{"wallet_id":"<wallet-id>","spend":"<psbt>","escape":"<psbt>"}}
```

The wallet ID must match the sealed wallet. Refresh accepts 1 through 24 inputs, and its
outputs must all pay the vault, with at most one vault output per input. A Spend pairs a
hot-class transaction with one escape-class transaction spending the same non-empty set of
outpoints in any order; each may include vault change. The Escape uses version 2, zero
locktime and sequence `0xfffffffd` on every input, and its escape outputs must meet the sealed
coverage percentage of its total input value. The removed `escape_bumps` field and the
removed `clawback` arm refuse as `request:schema`.

Stage 2 verifies each output by deriving scripts from the sealed descriptors. A foreign
output gives `DEST_NOT_ALLOWED:destination_allowlist`, or
`CHANGE_NOT_DERIVABLE:verified_change` when its PSBT map carries a derivation hint. Spend
validates its primary member first, then its Escape. Policy and classification checks on
the Escape prefix the check name with `escape:`. See the full request grammar, PSBT key types
and exact refusal lines. [Validator reference](validator.md)

Exit 0 writes the display or help to stdout. A validation refusal exits 1 with a code and an
explanation on two stderr lines and empty stdout. Refusal codes start with `vault:`,
`request:`, or `stage-<number>:<member>:`. Stream errors exit 1. Usage errors exit 2 and print
the synopsis on stderr.

The display has LF line endings and lists every output in transaction order using its
zero-based output index. A Spend display lists the primary, then the Escape.

```text
vault <wallet_id hex> authorization (caller hint; the sealed state is authority)
vault-refresh transaction: <fee> sat fee, <outflow> sat leaving the vault, <n> input(s)
  output <i>: <sat> sat to <payee> (vault change)
```

For accepted Refresh requests, each payee is the vault's Bech32 P2WSH address on the sealed
network, and the outflow is zero. Spend prints `primary hot-destination transaction` then
`escape-destination transaction` under the same vault header. Each member excludes its own
vault change from its outflow. Payees use Bech32, Bech32m or Base58Check addresses on the
sealed network where available and lowercase script hex otherwise. The library returns the
BIP143 digests with the display. The command prints the display.

## Report

```sh
btc-policy-verify verify /path/to/artifact-directory
btc-policy-verify verify --help
```

Exit 0 writes the report or help to stdout. A refusal exits 1 with a code and an explanation on
two stderr lines and empty stdout. Stream errors exit 1. Usage errors exit 2 and print the
synopsis on stderr. [Reader refusals](trust-boundary.md#reader-refusals)

The report is one compact ASCII JSON object followed by a newline. It encodes integers in
decimal, hashes as lowercase hex, and escapes JSON syntax, control characters, and non-ASCII
characters in strings. The list gives the member order.

1. `wallet_id`, `manifest_hash`, `vault_descriptor`, `template`
2. `allowlist`, `escape_descriptor`, `max_derivation_index`, `hot_max_per_tx`, `network`
3. `escape_feerate_floor`, `escape_coverage_pct`, `max_msg_bytes`
4. `policy_version`, `refresh_min_interval_secs`, `refresh_max_feerate`
5. `coordinator_auth_pubkey`, `pinned_endpoints`

The template's members are `user_key`, `threshold`, `node_keys`, `recovery_timelock`, and
`recovery_keys`, in that order. The allowlist ends with the escape descriptor. The endpoint
array contains one array per node and preserves every endpoint's order. `max_msg_bytes`
undergoes a checked conversion to Lean's `USize` (64 bits on the supported platform).
