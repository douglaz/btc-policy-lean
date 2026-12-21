# btc-policy-lean: a Bitcoin policy soft vault in Lean 4

A policy soft vault is a Bitcoin wallet whose everyday spends need two things: the user's key,
and signatures from `t` of `n` independent guardians that enforce the vault's policy. The default
federation is 3-of-5. Guardians accept a spend only to an allowlisted destination and within the
amount caps, and hold it for a configurable Hold delay during which the owner can freeze it.
Refresh consolidates coins back into the vault. A Duress PIN gets the same answers as the Normal
PIN until a deadline. The guardians then enter Lockdown, block the pending spend and authorize
only the pre-signed Escape to the escape wallet. That wallet can raise the Escape's
fee with CPFP. If the guardians are gone, two of three cold keys recover the coins after a
timelock.

Each guardian draws its own 256-bit signing key in memory at its ceremony and keeps it there. It
never writes its key or its PINs to a file, so a guardian that stops is lost for good. A 3-of-5
vault survives losing two. The vault is a standard P2WSH script and needs no change to Bitcoin's
consensus rules. The protocol is defined by a language-neutral specification,
[btc-policy-spec](https://github.com/douglaz/btc-policy-spec). This repository implements
Protocol v2, schema revision 5, and is checked against that specification at commit
[`7bde18b`](https://github.com/douglaz/btc-policy-spec/tree/7bde18b1fb3eb570a71e9f44cdec53b663323082).

## Status

**Experimental, pre-mainnet software. Do not use it with real mainnet funds.** It has had no
external security audit. What this project has checked itself:

- Lean 4 proofs about the executable core, replayed in the Lean kernel by `leanchecker --fresh`.
- The offline verifier, the operator kit, and the guardian node over TLS 1.3 with both ends
  authenticated, through test suites and planted faults that the gate must catch.
- A 3-of-5 regtest federation with crashes, outages, partitions and cold Recovery, and the same
  programs on five KVM virtual machines on one host.
- Paired Normal and Duress runs that compare message lengths and latency. This is a measurement,
  not a proof.

A guardian refuses `network = "bitcoin"` unless it is told explicitly that this is an approved
pilot. [SECURITY.md](SECURITY.md) has the scope of the evidence and how to report a
vulnerability. [The trust boundary](docs/trust-boundary.md) says what the programs rely on.

The node, the verifier and the published wire vectors are aligned with
[btc-policy-spec](https://github.com/douglaz/btc-policy-spec) at the commit named above. The
[node record](conformance/minimal-node.yml), the
[validator record](conformance/transaction-group-validator.yml) and the
[ceremony record](conformance/offline-ceremony-verifier.yml) map its requirements to evidence. A
row marked partial names what is missing.

## What this repository builds

| Target | What it is |
| --- | --- |
| `btc-policy-verify` | Offline verifier. Checks the five public files of a sealed ceremony and validates signing requests against them |
| `btc-policy-node` | One guardian of the federation, from its ceremony to its end |
| `btc-policy-operator` | The operator's kit: ceremony, spends, Refresh, freeze, status, watch, escape wallet, cold Recovery, backup check and retirement plan |
| `S25Core`, `S25Proofs`, `S25Exhibits` | The executable state machine the node runs, the proofs about it, and deterministic examples |

The build is self-contained Lean 4 with no external Lean package. Its native code is the
`secp-shim` package under `c/`, which wraps the pinned libsecp256k1 and holds the node's wiped
native buffers. The node and the operator kit also link the OpenSSL of the pinned package set for
TLS 1.3. The verifier does not.

## Quick start

You need x86-64 Linux and Nix with flakes enabled. The flake pins every dependency.

```sh
git clone https://github.com/douglaz/btc-policy-lean.git
cd btc-policy-lean
nix develop --no-update-lock-file
```

Inside that shell, build the three programs and verify a sample ceremony from the test fixtures.
The verifier prints a JSON report and exits 0.

```sh
lake build btc-policy-verify btc-policy-node btc-policy-operator
.lake/build/bin/btc-policy-verify verify tests/reader_sets/good-regtest
```

Build the proofs and replay them in the Lean kernel:

```sh
lake build S25Core S25Proofs S25Exhibits
lake env leanchecker --fresh S25Exhibits
```

To try a whole vault on regtest, follow the
[one-machine rehearsal](docs/operator-guide.md#13-rehearsal-on-one-machine). To check a change,
use the [local gate](#local-gate).

| Document | Read it for |
| --- | --- |
| [Operator guide](docs/operator-guide.md) | Running a vault, one flow at a time |
| [Trust boundary](docs/trust-boundary.md) | What is checked, what is trusted and what is out of scope |
| [Node reference](docs/node.md) | Routes, clocks, state, and what the tests do not cover |
| [F22 empirical report](docs/f22-empirical-report.md) | The Normal and Duress measurements and their limits |
| [Pilot kit](deploy/pilot/README.md) | Five guardian VMs under KVM, on regtest or public signet |
| [Security policy](SECURITY.md) | Evidence scope and private vulnerability reports |

The rest of this page is the technical reference.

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

The verifier checks the five public artifacts of a sealed ceremony for mutual consistency
and verifies every channel endorsement under the signing keys in the supplied vault
descriptor. Use a trusted descriptor or wallet ID to identify the ceremony you intended to
verify. It also validates Refresh and Spend requests, where a Spend carries one Escape, and
shows each transaction's fee, outflow and outputs.

## Revision-5 node

`btc-policy-node --help` prints the usage and exits 0. Invalid argument lists print it on
standard error and exit 2.

```text
Usage: btc-policy-node --help
       btc-policy-node --ceremony DIR [--allow-weak-kdf]
       btc-policy-node --endorse DIR FILE [--pilot-mainnet]
       btc-policy-node --start DIR FILE [--pilot-mainnet]
```

A guardian is one process, from its ceremony to its end. `--ceremony DIR` is that process. It
draws a 256-bit signing key from the system's random generator into locked memory, derives
its channel key, reads the Normal PIN and the Duress PIN as two lines on standard input (a
terminal suppresses echo) and hashes them into two PIN slots it keeps in locked memory. It prints the
public bundle the coordinator assembles, `{"signing_pubkey", "channel_pubkey"}`, writes the
same to `DIR/bundle.json`, and then answers requests on the owner-only Unix socket
`DIR/ceremony.sock`. No private key and no PIN slot is ever written anywhere, and the process
allows no core dump. `DIR` must be an owner-only (0700) folder on tmpfs or ramfs. An explicit
`BTC_POLICY_ALLOW_DURABLE_STORAGE=1` permits another filesystem. The guardian then prints one
warning for the folder and one for each configuration it opens there, on standard error.

`--endorse DIR FILE` and `--start DIR FILE` are requests to the guardian running in `DIR`; the
command prints its answer and exits with its status. On `--endorse` the guardian checks the
public unsigned template, which must be its own entry and hold no credential, and returns the endorsement signed with the
key it holds. On `--start` it loads the configuration `FILE`, runs the startup checks, binds
its listener and claims the configuration generation. It then removes the ceremony socket
and serves in the same process. A start its checks refuse leaves the
guardian waiting for another request. [Operator guide](docs/operator-guide.md#2-start-each-guardians-ceremony)

A configuration with `network = "bitcoin"` exits 135 at start and at endorsement unless the
request carries `--pilot-mainnet`. The built-in test signer of the operator kit has no such
setting: it never signs for `bitcoin`. `--allow-weak-kdf`, or `BTC_POLICY_ALLOW_WEAK_KDF=1` in
the ceremony's environment, hashes the PIN slots at a cost below the production floor and is
for throwaway regtest guardians only. The ceremony then prints one warning on standard error.

The started guardian serves the configuration on `listen_port`: in plaintext on `127.0.0.1`
when the manifest pins loopback endpoints, and over TLS 1.3 when it pins routable ones. The
configuration descriptor stays open for the life of the process. Its filesystem must be
tmpfs or ramfs, under the same override as `DIR`.

Startup runs the same revision-5 public validator as `btc-policy-verify` on the sealed
manifest fields of the configuration, recomputing the manifest hash and checking every
endorsement, before any local check. A revision-4 or older configuration exits 17. The local
checks follow: timing ranges, the read credential against the PIN slots, the configuration
inode, the guardian's signing and channel keys against its entry, the chain backend, the
listener bind and the generation claim. At the serving point the guardian prints five lines on
its own standard output, and `--start` prints the last. The public keys are lowercase hex
compressed secp256k1 points.

```text
node_id ID
signing_pubkey HEX
channel_pubkey HEX
started deadline thread, release and watch drivers
serving point reached
```

The routes, state, clocks, the cumulative regtest journey and what the tests do not cover
are in the node reference. [Node reference](docs/node.md)

### Node configuration and keys

The configuration reader checks the vault descriptor, roles, timing and policy bounds, the
chain backend and the channel manifest. It reads the TOML subset used by node configuration
files. Assignments use bare keys, single-line strings, decimal integers and flat arrays. The
required tables are `chain_backend`, `channel` and `[[channel.nodes]]`. The optional tables are
`pin_attempt_budget`, `escape_operator` and `read_auth`. Duplicate keys, duplicate tables and unknown keys
are fatal.

The file holds no secret of the guardian's own: no key, no key-derivation input and no PIN
slot. A file that names one of the earlier format's keys `node_key_salt`, `node_key_ops`,
`node_key_mem_kib`, `pin_normal_hash` or `pin_duress_hash`, or holds a `[[pin_slots]]` table,
exits 138 with the key's name.

Required top-level keys are `listen_port`, `descriptor`, `allowlist`, `escape_descriptor`, `max_derivation_index`,
`hold_secs`, `max_commitment_age_secs`, `hot_max_per_tx`, `hot_max_per_window`,
`hot_window_secs`, `protocol_version`, `network`, `policy_version` and `coordinator_auth_pubkey`.
Protocol version is 5. The configuration
recognizes bitcoin, signet and regtest. The regtest evidence includes loopback, routable
addresses between network namespaces, and five KVM guests on one host.

The six timing values (`hold_secs`, `duress_delay_secs`, `epsilon_secs`,
`combine_slack_secs`, `delivery_horizon_secs` and `max_commitment_age_secs`) are node-local.
They sit outside the sealed manifest hash, and each node checks their ranges at startup.

| Optional top-level key | Default |
| --- | --- |
| `combine_slack_secs` | 180 |
| `duress_delay_secs` | 0 |
| `epsilon_secs` | 60 |
| `delivery_horizon_secs` | 60 |
| `refresh_min_interval_secs` (sealed) | 2,592,000 |
| `refresh_max_feerate` (sealed) | 100 |
| `escape_coverage_pct` (sealed) | 95 |
| `escape_feerate_floor` (sealed) | 1 |

The manifest hash covers the sealed values. A file that leaves one out states its default, so it
starts only under a manifest that seals the default; otherwise startup exits 115 with
`manifest-hash-mismatch`. The channel key `max_msg_bytes` follows the same rule.

With the default delivery horizon and combine slack, the Escape export window is `(T + 60, T + 180]`.

Startup requires `[channel]` with `node_id`, `expected_manifest_hash` and one
`[[channel.nodes]]` entry per member. Each entry has `node_id`, `signing_pubkey`,
`channel_pubkey`, `channel_endorsement` and `endpoints`. `[chain_backend]` requires
`rpc_addr` and base64 `auth` encoding `user:password`.

The endpoints of a manifest take one form. Either every endpoint is `127.0.0.1:<port>`, or
every endpoint is a routable `host:port`: an IPv4 literal, a bracketed IPv6 literal or a
static host name, each in its one canonical text and none of them a loopback or unspecified
address or a name under `localhost`. A manifest that mixes the forms, or pins an endpoint in
neither, exits 115 with the verifier's reason. Under the routable form every connection to a
node runs TLS 1.3 with a certificate bound to a sealed key. A host name only finds a route:
the sealed key in the handshake names the far end. [F74 wire profiles](docs/f74-wire-profiles.md)

| Optional channel key | Default |
| --- | --- |
| `max_msg_bytes` (sealed) | 1,048,576 |
| `max_active_candidates` | 1,024 |
| `max_candidate_store_bytes` | 67,108,864 |
| `per_peer_quota_per_min` | 600 |
| `max_concurrent_channel_requests` | 64 |
| `max_response_bytes` | 65,536 |
| `per_send_deadline_secs` | 5 |

`[pin_attempt_budget]` defaults to `max_attempts = 5`, `window_secs = 3600`,
`backoff_schedule = [0]` and `lockout_secs = 900`.

The guardian hashes the two PINs at its ceremony into two slots it keeps in memory: Argon2id
v19 with three passes, 65,536 KiB and four lanes, a fresh 16-byte salt for each, a 32-byte
verifier and a one-byte role mask. The slots are kept in locked memory in a random order, and no
value in them names a role. The Carrier KDF takes the slots' version and cost and a fresh 32-byte salt from
`getrandom`. [PIN slots](docs/node.md#pin-slots)

`[escape_operator]` names the escape wallet that may receive a below-floor Escape parent for
this vault. It takes a numeric `recipient`, `credential_hex` (64 lowercase hex characters, a
32-byte secret) and an `endpoint` that is `127.0.0.1:<port>` or a routable `host:port`.
A routable endpoint also takes `tls_pubkey_hex`, the 64 lowercase hex characters of the
Ed25519 public key in the wallet's TLS certificate. The key is required with a routable
endpoint and refused with a loopback one (exit 119). The wallet must prove the credential,
which is never sent, before the node gives it a parent. A node with an escape operator must
have `delivery_horizon_secs` below `combine_slack_secs`, or startup exits 118: the export
runs strictly past `T + delivery_horizon_secs` and no later than `T + combine_slack_secs`.
[Escape operator export](docs/node.md#escape-operator-export)

`[read_auth]` and the top-level `listen_addr` are optional and apply to a routable manifest
only. With a loopback manifest either one exits 128. `[read_auth]` takes one key,
`bearer_hex`: 64 lowercase hex characters, a 32-byte secret that authorizes `GET /pending`,
`/events` and `/healthz` and nothing else. Startup exits 127 when it repeats the coordinator
auth key, a PIN, a PIN slot verifier or the escape operator credential.
`listen_addr` is the `host:port` the listener binds. Its port must equal `listen_port` and
its host is `0.0.0.0`, `[::]` or a routable IP literal. Without it the listener binds the
host of the node's own first endpoint, and the first address of that host when it is a name.
A pinned host name of the node's own that resolves to nothing at startup exits 130.

The signing key is drawn once, at the ceremony: 32 bytes from `getrandom`, drawn again if
they are zero or not below the group order, loaded into a locked allocation and wiped where
they were read. The signing and channel scalars are held in locked allocations for the life
of the process. At a start the guardian checks the manifest hash and endorsements, that its
signing key is a member of the vault descriptor and is its entry's, its channel key and its
local endpoint.

### Chain backend

Startup requires a numeric 127.0.0.1 RPC endpoint and checks chain identity, download
status, the synced transaction index and incremental relay fee in that order. A failing check
exits 120. Wallet creation failure warns and leaves the slow scan available. The test shell
supplies Bitcoin Core 31.1.0. The client posts directly with a single deadline and refuses
redirects. It checks transaction bytes, txids, block headers and merkle roots locally. Core
supplies previous outputs, active membership, mempool state and acceptance policy. Every
transaction handoff to Core goes through the node's poison guard.

### Listener and one-shot startup

The configuration inode holds `user.btc-policy.lockdown.v1` and
`user.btc-policy.generation.v1`. Load creates the latch empty or adopts the existing value.
Startup binds the listener, claims the generation with a create-only write, starts the
deadline thread and the release and watch drivers, and only then accepts. A second start on
the inode exits 123, including through a hard link. Lockdown publishes the volatile
latch before it writes and syncs the attribute; a failed write still keeps the latch closed.
The listener admits at most 128 connections, reads at most 16 KiB of headers and closes a
header read after five seconds.

A loopback manifest gets a plaintext listener on `127.0.0.1`, with unauthenticated reads. A
routable manifest gets a TLS 1.3 listener and no plaintext one. It serves a connection only
if the connection arrived at one of the node's own pinned endpoints. It drops a `/channel`
caller whose certificate is not bound to a member's channel key, and a `/sign` caller whose
certificate is not bound to the coordinator auth key, without a response and before reading
a body. It answers `/pending`, `/events` and `/healthz` with an empty HTTP 401 unless the
caller holds the coordinator's certificate or the read credential. A node that cannot create
its TLS key and certificate at startup exits 129.

### Startup refusals

Each refusal prints the listed message on standard error and exits with the listed status.

| Exit | Error | Message | What to do |
| --- | --- | --- | --- |
| 10 | `syntax` | invalid TOML configuration | Open the file at the reported place and repair the TOML: bare keys, single-line strings, decimal integers, flat arrays. |
| 11 | `duplicate` | duplicate TOML key or table | Remove the repeated key or table. |
| 12 | `unknownTable` | unknown TOML table | Remove the table, or correct its name to one of the tables listed above. |
| 13 | `unknownTopKey` | unknown top-level configuration key | Remove the key or correct its name. |
| 14 | `unknownTableKey` | unknown configuration table key | Remove the key or correct its name inside its table. |
| 15 | `missing` | missing required configuration key | Add the missing key. A file from `ceremony seal` has them all: check that the template was completed. |
| 16 | `type` | wrong configuration value type or integer width | Write the value in its type: a quoted string, a decimal integer in range, or a flat array. |
| 17 | `version` | unsupported protocol version (expected 5) | This file is from an older protocol revision. Run a new ceremony for revision 5; older files are not migrated. |
| 18 | `network` | allowed networks are bitcoin, signet and regtest | Set `network` to `bitcoin`, `signet` or `regtest`. |
| 23 | `coordinatorKey` | invalid compressed coordinator public key | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 24 | `descriptorSyntax` | invalid vault descriptor | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 25 | `descriptorWsh` | vault descriptor must be wsh | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 26 | `descriptorMiniscript` | vault descriptor must contain raw miniscript | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 27 | `descriptorOr` | vault descriptor must use or_i | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 28 | `descriptorNormal` | invalid normal branch | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 29 | `descriptorRecovery` | invalid recovery branch | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 30 | `recoveryHeight` | recovery timelock must be time-based | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 31 | `recoveryWidth` | recovery timelock exceeds its field width | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 32 | `recoveryMultisig` | recovery must be 2-of-3 | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 33 | `descriptorKey` | invalid definite compressed vault key | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 34 | `descriptorDuplicate` | duplicate vault key | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 35 | `threshold` | normal threshold must be at least two | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 36 | `federationSize` | normal federation size must be twice the threshold minus one | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 37 | `federationLimit` | normal federation exceeds 15 nodes | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 38 | `descriptorOrder` | vault node keys must be in canonical order | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 39 | `holdAge` | hold must be shorter than maximum commitment age | Change the node-local timing value so the stated bound holds, then start again. |
| 40 | `windowAge` | hot window must cover maximum commitment age | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 41 | `zeroTxCap` | hot transaction cap must be positive | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 42 | `zeroWindowCap` | hot window cap must be positive | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 43 | `hotCaps` | hot transaction cap exceeds hot window cap | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 44 | `combineSlack` | combine slack must be at least 20 seconds | Change the node-local timing value so the stated bound holds, then start again. |
| 45 | `refreshInterval` | refresh interval must be positive | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 46 | `refreshFee` | refresh feerate cap must be positive | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 47 | `epsilonAge` | epsilon exceeds maximum commitment age | Change the node-local timing value so the stated bound holds, then start again. |
| 48 | `duressAge` | duress delay exceeds maximum commitment age | Change the node-local timing value so the stated bound holds, then start again. |
| 49 | `deliveryZero` | delivery horizon must be positive | Change the node-local timing value so the stated bound holds, then start again. |
| 50 | `deliveryAge` | delivery horizon must be shorter than maximum commitment age | Change the node-local timing value so the stated bound holds, then start again. |
| 51 | `coverage` | escape coverage must be 51 to 100 percent | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 52 | `completeCoverage` | 100 percent escape coverage requires a zero feerate floor | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 53 | `holdSlack` | hold and combine slack exceed maximum commitment age | Change the node-local timing value so the stated bound holds, then start again. |
| 54 | `escapeAbsent` | escape descriptor is absent from the allowlist | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 55 | `escapeDescriptor` | invalid escape destination descriptor | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 56 | `allowDescriptor` | invalid allowlist destination descriptor | The sealed values are wrong for this vault: take the node's template from the sealed ceremony again. Do not edit them by hand. |
| 57 | `escapeMainFlavor` | escape descriptor requires xpub, found tpub | The vault is on bitcoin: the escape wallet must give an `xpub`. Run the ceremony again with it. |
| 58 | `escapeTestFlavor` | escape descriptor requires tpub, found xpub | The vault is on a test network: the escape wallet must give a `tpub`. Run the ceremony again with it. |
| 59 | `allowMainFlavor` | allowlist descriptor requires xpub, found tpub | The vault is on bitcoin: every allowlist descriptor must use an `xpub`. Run the ceremony again. |
| 60 | `allowTestFlavor` | allowlist descriptor requires tpub, found xpub | The vault is on a test network: every allowlist descriptor must use a `tpub`. Run the ceremony again. |
| 69 | `equalSalts` | the two PIN slot salts are equal | The ceremony drew one salt twice. Start the ceremony again. |
| 70 | `attempts` | PIN attempt limit must be 1 to 1024 | Set `max_attempts` in `[pin_attempt_budget]` to 1 through 1024. |
| 71 | `attemptWindow` | PIN attempt window must be positive | Set `window_secs` in `[pin_attempt_budget]` above zero. |
| 72 | `attemptBackoff` | PIN attempt backoff schedule must be nonempty | Give `backoff_schedule` at least one entry; `[0]` means no backoff. |
| 73 | `attemptLockout` | PIN attempt lockout must be positive | Set `lockout_secs` in `[pin_attempt_budget]` above zero. |
| 74 | `backendMissing` | channel configuration requires a chain backend | Add `[chain_backend]` with the node's own Bitcoin Core. |
| 75 | `backendAddress` | invalid chain backend RPC socket address | Set `rpc_addr` to `127.0.0.1:<port>` of the node's own Bitcoin Core. |
| 76 | `backendAuth` | chain backend auth must encode user:password in base64 | Set `auth` to the base64 of `user:password` for that Bitcoin Core. |
| 77 | `coordinatorUser` | coordinator public key equals user public key | The coordinator key must be its own key. Generate a new coordinator key and run the ceremony again. |
| 78 | `coordinatorNode` | coordinator public key equals a node signing public key | The coordinator key must be its own key. Generate a new coordinator key and run the ceremony again. |
| 79 | `coordinatorLocalChannel` | coordinator public key equals local channel public key | The coordinator key must be its own key. Generate a new coordinator key and run the ceremony again. |
| 80 | `channelMissing` | channel configuration is required to reach the serving point | Take the `[channel]` table from the sealed ceremony's template for this node again. |
| 81 | `concurrency` | channel concurrency bound is unrepresentable | Lower `max_concurrent_channel_requests`. |
| 82 | `sendDeadline` | channel send deadline must be positive | Set `per_send_deadline_secs` above zero. |
| 83 | `listenPort` | listen port must be nonzero | Set `listen_port` to the port of this node's first sealed endpoint. |
| 84 | `nodeCount` | channel node count differs from the descriptor | Take the `[channel]` table from the sealed ceremony's template for this node again. |
| 85 | `nodeOrder` | channel node ids must be contiguous in canonical order | Take the `[channel]` table from the sealed ceremony's template for this node again. |
| 86 | `nodeSigning` | channel node signing key differs from the descriptor | Take the `[channel]` table from the sealed ceremony's template for this node again. |
| 87 | `nodeChannelKey` | invalid channel node public key | Take the `[channel]` table from the sealed ceremony's template for this node again. |
| 88 | `nodeChannelCoordinator` | channel node public key equals coordinator public key | Take the `[channel]` table from the sealed ceremony's template for this node again. |
| 89 | `endpointEmpty` | channel node must have at least one endpoint | Take the `[channel]` table from the sealed ceremony's template for this node again. |
| 90 | `endpointSyntax` | channel endpoint is not a canonical socket address | Take the `[channel]` table from the sealed ceremony's template for this node again. |
| 91 | `endpointLoopback` | channel endpoints must all be 127.0.0.1 or all routable hosts | Take the `[channel]` table from the sealed ceremony's template for this node again. |
| 92 | `endpointShared` | channel endpoint is shared by different nodes | Take the `[channel]` table from the sealed ceremony's template for this node again. |
| 93 | `ownId` | local channel node id is out of range | Set `node_id` in `[channel]` to this node's place in the descriptor, or take the right node's template. |
| 94 | `ownSigning` | local channel node id names a different signing key | This file is another guardian's template. Use the one whose `signing_pubkey` this guardian printed at its ceremony. |
| 95 | `manifestExpected` | expected manifest hash must be 32 bytes of hex | Take the `[channel]` table from the sealed ceremony's template for this node again. |
| 96 | `manifestMismatch` | WRONG_MANIFEST | The file is not the sealed generation. Take this node's template from the sealed ceremony again and compare its `manifest_hash` with the one every guardian confirmed. |
| 97 | `endorsement` | invalid channel endorsement | An endorsement does not verify. Ask that guardian to run `--endorse` again, then seal again. |
| 98 | `ownChannel` | derived local channel public key differs from the manifest | The template's channel key is not this guardian's. Take this node's template from the sealed ceremony again. |
| 99 | `ownEndpoint` | local endpoints omit the listen port | Set `listen_port` to the port of one of this node's sealed endpoints. |
| 100 | `ownFirstEndpoint` | first local endpoint does not match the listen port | Set `listen_port` to the port of this node's first sealed endpoint. |
| 101 | `configRead` | configuration file open or read failed | Check the path. The file must belong to the user that runs the guardian and grant its group and others nothing: `chmod 600`. |
| 102 | `durableStorage` | configuration filesystem must be tmpfs or ramfs | Put the ceremony folder and the file on tmpfs or ramfs, such as a folder under `/dev/shm`. Only a throwaway regtest guardian may set `BTC_POLICY_ALLOW_DURABLE_STORAGE=1`. |
| 103 | `hardening` | process hardening failed | The process could not switch off core dumps. Run the node as an ordinary service user without a wrapper that forbids `prctl` or `setrlimit`. |
| 110 | `keyLock` | allocating or locking a key failed | Raise the memory-lock limit for the service and start the ceremony again. |
| 111 | `keyPublic` | public key derivation failed | Start again. If it repeats, the build is faulty: reinstall the binary from a verified build. |
| 112 | `channelDerivation` | channel key derivation failed | Start again. If it repeats, the build is faulty: reinstall the binary from a verified build. |
| 113 | `signingMembership` | guardian signing public key is absent from the vault descriptor | This guardian is not a member of the file's vault: the file is another vault's, or a copy started by a new guardian, whose key no vault seals. A guardian that stopped is lost; `status` counts it. |
| 114 | `random` | carrier salt generation failed | The kernel gave no randomness. Start again once the host has finished booting. |
| 115 | `sharedManifest` | sealed public manifest refused: `<reason>` | The sealed manifest fails the public validator for the printed reason. Take this node's template from the sealed ceremony again. Do not edit it. |
| 116 | `operatorEndpoint` | escape operator endpoint must be 127.0.0.1 or a routable host, with a nonzero port | Set `endpoint` in `[escape_operator]` to `127.0.0.1:<port>` or a routable `host:port`. |
| 117 | `operatorCredential` | escape operator credential_hex must be 64 lowercase hex characters | Copy `credential_hex` from the escape wallet's `init` output. |
| 118 | `operatorHorizon` | escape operator needs a delivery horizon below the combine slack | Lower `delivery_horizon_secs` below `combine_slack_secs`. |
| 119 | `operatorTlsKey` | escape operator tls_pubkey_hex is 64 lowercase hex characters, required off loopback only | With a routable endpoint, set `tls_pubkey_hex` to the key `escape-wallet init` printed. With a loopback endpoint, remove it. |
| 120 | Backend startup | backend check failed | Start this node's Bitcoin Core, let it finish syncing with `txindex=1` on the vault's network, then start the node. |
| 121 | Driver startup | driver startup failed | The ceremony socket was already closed, so the guardian has ended and its key with it: `status` counts it as lost. Check the host's thread and memory limits before the next ceremony. |
| 122 | Configuration attributes | configuration extended attributes are unavailable | The filesystem keeps no extended attributes. Put the file on tmpfs. |
| 123 | Configuration generation | configuration generation has already run | This file has already started a guardian, and that is final. If that guardian is gone, it is lost with its key: `status` counts it. |
| 124 | Listener startup | listener bind failed | Another process holds the port, or the address is not on this host. Free the port or correct `listen_addr` and retry with the waiting guardian. |
| 125 | `listenAddr` | listen_addr must be 0.0.0.0, [::] or a routable IP literal, with the listen port | Set `listen_addr` to `0.0.0.0`, `[::]` or one of this host's routable addresses, with the port of `listen_port`. |
| 126 | `readAuth` | read_auth bearer_hex must be 64 lowercase hex characters | Set `bearer_hex` to 64 lowercase hex characters of fresh randomness. |
| 127 | `readAuthReuse` | read credential repeats a key, a PIN, a PIN digest or another credential | Generate a fresh read credential. It must repeat no other secret. |
| 128 | `routableOnly` | listen_addr and read_auth need routable endpoints | Remove `listen_addr` and `[read_auth]`: a loopback vault takes neither. |
| 129 | `tlsIdentity` | TLS identity could not be created | Start again. If it repeats, the linked OpenSSL is faulty: reinstall the binary from a verified build. |
| 130 | Listener startup | local endpoint host name does not resolve | Make this node's own sealed host name resolve on this host, then start again. |
| 135 | `mainnetPilot` | network bitcoin needs the explicit pilot setting --pilot-mainnet | Stop unless this is an approved pilot. Then pass `--pilot-mainnet` at every start and endorsement of this vault. |
| 136 | `bundleFile` | ceremony bundle file cannot be written | Check standard output and make sure the ceremony folder is writable and has room on its tmpfs. |
| 137 | `pinInput` | the ceremony needs two different PIN lines of 1 to 63 bytes | Start the ceremony again and type the two PINs, one per line. They must differ and each be 1 to 63 bytes. |
| 138 | `retiredKey` | configuration holds the retired key `<name>`: the guardian keeps its keys and PIN slots in memory | The file is in the earlier format, or was edited. Take this node's template from a sealed ceremony of this revision and complete only its `REPLACE-ON-THE-GUARDIAN` values. |
| 139 | `ceremonyFolder` | ceremony folder must be an owner-only (0700) directory | Create the folder with `mkdir -m 700` as the user that runs the guardian. |
| 140 | `ceremonySocket` | ceremony socket could not be opened | Another guardian runs in this folder, or the folder's path is too long for a socket. Use a folder of its own with a short path. |
| 141 | `guardianUnreachable` | no running guardian answered on the ceremony socket | No guardian runs in this folder, or it has started already and closed its socket. Name the folder its `--ceremony` runs in. |
| 142 | `ceremonyRequest` | malformed ceremony request | Run `--endorse` or `--start` from the installed `btc-policy-node` of the same build as the guardian. |
| 143 | Start checks | start failed before the generation claim: `<fault>` | A start step failed on this host, such as a write to a full log. Remove the named fault and start again: the guardian still waits. |
| 144 | `templateSecret` | the endorsement template holds a credential: it must be the public unsigned template | Endorse the unsigned template with every `REPLACE-ON-THE-GUARDIAN` value still in place. Write the credentials into the sealed configuration only. |

## Operator kit

`btc-policy-operator --help` prints every command. A refusal prints `refused: <reason>` on
standard error and exits 1, and an invalid argument list prints the usage and exits 2.
`status` exits 3 when something needs attention, `watch` exits 3 when it raised an alert,
and `backup verify` exits 3 when a check was not run. The guide gives one flow per section, each step with its command and the output
to expect. [Operator guide](docs/operator-guide.md)

| Command | What it does |
| --- | --- |
| `ceremony assemble`, `ceremony seal` | Build the five public artifacts and one secret-free template per guardian from public values only |
| `key new` | Make the coordinator's request key, or a throwaway key for the test signer |
| `spend plan`, `spend submit` | Plan a Hot spend with its Escape as PSBTs and as a request `btc-policy-verify validate` displays, and send the signed pair under a PIN |
| `refresh plan`, `refresh submit` | Consolidate the vault's coins back into the vault |
| `freeze` | Send a saved pair again under the second PIN, which locks the federation down |
| `status` | Poll every guardian and say what the answers mean for the vault |
| `watch` | Poll on a timer and raise six alert classes as JSON lines to a log and an alert program: a guardian unreachable or stale, quorum losses, Lockdown, a recovery-path spend, a burst of freshness rejects, a pending commitment the journal does not hold. [Watch](docs/operator-guide.md#watch) |
| `escape-wallet init`, `escape-wallet serve` | Run the escape wallet that pays for a below-floor Escape |
| `recover plan`, `recover finalize` | Move the coins with two cold keys and no guardian, after the timelock |
| `backup challenge`, `backup verify` | Check a backup before the vault is funded |
| `retire plan` | State the routes out of a vault and check a successor |
| `test-sign` | Sign with a key file on a test network. It never signs for `bitcoin` |

**What one window can release.** `hot_max_per_window` is a bound on each guardian's own
window, not on the vault. A spend needs `t` guardians and each counts it against its own
window, so the federation as a whole releases at most `n × hot_max_per_window / t` in one
window: five thirds of the configured value for 3-of-5. With `k` guardian keys extracted the
bound is `(n − k) × hot_max_per_window / (t − k)`: twice the value with one key out, three
times with two. `status` prints these numbers for the sealed vault
(`S25.federationSpendBound`).

`tests/regtest/drill.sh` runs every flow of the guide with the installed binaries alone: five
guardians in their own network and mount namespaces, a coordinator, an escape wallet and the
cold key holders. It ends with a scan of everything the coordinator holds for every secret of
the run, and writes a drill record. [Operator drill](docs/operator-guide.md#12-the-drill)

`deploy/pilot/` runs the same programs on five guardian VMs under KVM, with no root at any
step: a user-space LAN between them, outbound networking for public signet, and a desk
namespace for the coordinator. Its eleven drills cover spends, Duress, the escape wallet,
link delay and loss, partitions, a backend outage, guardian deaths with cold Recovery, an
unrequested pending spend stopped by `watch` and `freeze`, a rebooted guardian, a stepped
clock and the F22 wire check, on regtest or on public signet with valueless coins.
[Pilot kit](deploy/pilot/README.md) [Pilot report template](docs/pilot-signet-report.md)

### Regtest ceremony and checks

The configuration suite generates a throwaway regtest vault on tmpfs and checks the resulting
TOML files with `node-test`, against PIN slots it builds at the small test cost; the test-only
weak KDF flag keeps these checks fast. A guardian's ceremony without the flag hashes both PIN
slots with three Argon2id passes, 65,536 KiB and four lanes.
`--verify` independently checks the public artifacts with the offline verifier.

```sh
python3 -I tests/node/ceremony.py EVIDENCE --allow-weak-kdf --verify "$INSTALL/bin/btc-policy-verify"
python3 -I tools/gate.py --node-stage node-config
python3 -I tools/gate.py --node-stage node-kdf-vectors
python3 -I tools/gate.py --node-stage node-key-heap
```

The ceremony writes public evidence to `EVIDENCE`, scans it for its own generated secrets and
removes the temporary configurations at exit. Use `--allow-weak-kdf`, here and on a
guardian, only for throwaway regtest fixtures.

The configuration stage covers the load refusals and the scalar boundaries 0, 1, q − 1, q
and 2²⁵⁶ − 1. The vector stage checks BLAKE2b, Argon2id, the PIN slot vectors and the
published channel-key vector, including both native public keys. The key heap stage runs a
guardian ceremony on a known test draw and two known PINs, scans every writable mapping of
the waiting process for the drawn key, its channel key, both PINs and their Argon2id states,
and checks that it detects a deliberately retained draw.

`tests/node/journey.sh` runs the cumulative 3-of-5 regtest journey against the installed
node and verifier. [Cumulative journey](docs/node.md#cumulative-regtest-journey)

`tests/regtest/run.sh` runs the same binaries as a 3-of-5 federation over five Bitcoin Core
regtest backends, with Recovery, crash, outage and partition faults.
[Regtest federation](docs/regtest-federation.md)

`tests/regtest/multihost.sh` runs the same binaries as five nodes and five backends on
separate routable addresses, one network namespace each, over TLS 1.3. It checks who each
route serves, captures the packets between the hosts and checks that none carries plaintext.
[Multi-host regtest](docs/regtest-federation.md#multi-host-regtest)

`tests/regtest/f22.sh` measures paired Normal and Duress runs of the same binaries before `T`.
It compares request and reply lengths and latency on eight surfaces. `F22_TRANSPORT=mtls`,
the default, runs the federation on the multi-host topology over TLS 1.3, and
`F22_TRANSPORT=loopback` runs it over plaintext loopback.
[F22 empirical report](docs/f22-empirical-report.md)

## Formal core and proofs

`S25Core` defines the executable state transitions, `S25Proofs` proves the six system laws,
and `S25Exhibits` runs the deterministic witnesses. The installed node holds one `S25Core`
state per process and steps it through thin adapters for HTTP, the channel, clocks and
Bitcoin Core. `Node.S25Agreement` proves that those adapters agree with the core's steps and
projections. The full gate replays the libraries and the agreement in the Lean kernel and
checks the planted controls.

On top of the six laws the core proves three guarantees for an owner under coercion or with a
compromised guardian in the federation.

- **The freeze holds across the federation.** Take a set of guardians large enough that the
  rest are fewer than `t`, such as any `t` of `2t − 1`. Once they are armed, a Hot spend none
  of them had signed never collects `t` distinct signers, in whatever order messages arrive
  and whichever links are cut, and none of them hands it off (`duressFreezeBlocksQuorum`,
  `holderQuorumBlocks`). No other node hands it off either, given that every share a node
  stores was really signed (`duressFreezeBlocksHandoff`). A holder decision arms on the
  Duress PIN whether or not the request was accepted, and opens a pair only for an accepted
  one (`holderDecisionArmsOnDuress`).
- **After Lockdown only the Escape leaves.** A locked-down node authorizes nothing but an
  Escape (`lockdownOnlyEscape`), and no relay or partial from a peer makes it drop a selected
  Escape while the step's clocks are inside the window of the deadline the node held
  (`peerCannotCloseEscapeWindow`).
- **Deadlines only tighten.** No step lowers the deadline ratchet or a high-water mark
  (`ratchetMonotone`). An armed deadline can be pulled earlier and never pushed past the
  present (`armedDeadlineNeverLater`). A Lockdown that is due stays due, and the next tick
  latches it under any wall clock (`dueStaysDue`, `dueTickLocks`). A registered candidate
  keeps its schedule, so no replay or relay shortens a Hold (`residentScheduleImmutable`,
  `holdNeverShortened`).

Their limits are stated next to the theorems. A share exposed before its guardian armed is
never revoked, so the freeze covers only what the blocking set had not already signed. The
core's signatures are abstract, so the handoff clause for nodes outside the blocking set takes
the unforgeability of stored shares as a premise. The
Escape window is measured against the deadline before the step: a due deadline can slide to
the present on a later acceptance. A wall clock rolled back before the ratchet or a tick has
reached the deadline is a clock fault the theorems do not cover. The theorems are about the
executable core under the premises they state, and `Node.S25Agreement` ties the installed
node to that core. Timing and resource side channels stay empirical.

The Hot caps count a spend's destination outputs plus its miner fee, per transaction and in
the rolling window. Each node keeps its own window, so the federation-wide bound is `h / q`
windows for `h` honest nodes and `q` honest signatures per spend: 5/3 of `hot_max_per_window`
for a clean 3-of-5, and three windows with two keys extracted (`law5HotCharge`,
`federationSpendBound`). [Hot caps](docs/node.md#hot-caps)

## Validate a signing request

Run the installed executable with the five-file artifact directory and a request file.

```sh
btc-policy-verify validate /path/to/artifact-directory /path/to/request.json
btc-policy-verify validate --help
```

Validation first verifies the sealed artifacts, then opens the request. Use a regular UTF-8
file up to and including 64 MiB. The executable follows symlinks. The file contains one JSON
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
and exact refusal lines. [Validator reference](docs/validator.md)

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

## Local gate

On x86-64 Linux with Nix flakes enabled, run the quick gate from a persistent checkout
with a warm Lake build. Use the commit you started from as the comparison base.

```sh
tools/gate.sh quick --base HEAD
```

Use quick as the blocking check, with a two-minute budget including shell entry. It
considers commits since the base, staged differences from HEAD and unstaged
differences from the index, plus untracked files that Git does not ignore. Both
sides of a rename count even when a later edit reverses it. Quick stops itself 108
seconds after the launcher starts: it prints `quick: exceeded`, fails each unfinished
stage, stops its workers, removes their scratch copies and exits 1. The launcher's own
limit of 117 seconds, with two more for shutdown, is a backstop. If it fires, the exit
code is 124 or 137 and scratch copies may remain.
The quick registry checks the working tree, including unstaged renames. The frozen
registry checks tracked paths. Quick builds
the selected targets once and then runs independent checks in parallel on up to
eight CPUs. Run `python3 -I tools/measure_quick.py --base HEAD` to measure the same
command from outside the development shell.
For verifier inputs the quick gate runs the complete reader or validator suite that
reads them, including the suite's exact output comparisons.

The smoke step installs each selected executable with mode 0755 and runs it from
an unrelated directory with an empty environment. It runs the installed verifier on the selected reader or validator cases with the same expected
exit codes, stdout and stderr as the corresponding command-line checks.
The node checks run the installed node's help and usage commands, the S25 state, ingress,
partial, assembly and relay fixtures, the lifecycle and connection-limit suites, the
revision-5 manifest and wire vectors, the backend adapter cases and the node conformance
record check. The ELF stage checks both symbol tables for test hooks in the node and reserved
native node functions in all built executables. The full gate also walks the node's reachable
declarations and rechecks the node theorems with the Lean kernel in separate stages after the
parallel checks.

Each step reports its wall time and result. Quick reports the total time and exit
code. Exit 0 means pass, including an empty change. Exit 1 means a check failed.
Exit 2 means invalid arguments. Exit 3 means the full gate is required and the
selected quick checks passed. A path with no registry entry prints
`UNMAPPED: run the full gate before landing` even if another check fails. Paths
that require the full gate by design print `FULL REQUIRED` and the reason.

`tools/gate_registry.toml` maps paths to Lake targets, check names, case selectors,
planted controls, and the installed smoke step. Entries use `patterns` for paths,
`targets`, `checks`, `cases` and `controls` for named selections, `smoke = true` to
run the installed executable on the selected cases, and `full` to give a reason to
run the full gate for that entry's selections. Other matching entries still
contribute their quick checks. `optional = true` lets an entry's patterns match nothing,
as `.beads/**` does in a public export without the issue tracker. When a selected entry defers a control to the
full gate, a concurrent edit to its definition keeps that deferral unless
another selected entry requires the control in quick. In a path
segment, `*`, `?` and bracket sets follow case-sensitive shell glob syntax. A
whole `**` segment matches zero or more path components. Case selectors take the form
`suite:name`, where `*` names the entire suite. The registry self-check rejects uncovered
tracked files, cases and controls, required patterns with no tracked match, and unknown
targets, checks, cases or controls. Each planted control also compares its scratch
copy to the source and checks that the registry names it for any tracked file it
changed.

An entry for a C file under `c/` may add `functions`, a list of the file's
functions. Quick then uses that entry only when the change touches one of those
functions, or touches a line outside every function other than a blank one; a new
or deleted file, or one that does not follow the shim's layout (a header line at
column 0, then a line holding only `{`, then the body through a line holding only
`}`), uses every entry. Quick prints the changed functions and the controls it
leaves to the full gate, which every `c/` change requires and which runs every
control. The registry self-check rejects `functions` on a path that is not a C
file requiring the full gate and names that are not functions of the file. A
control registered for a file only through such entries must keep its plant
inside those functions: the plant mapping check names any other function or any
change outside a function.

Changes to standalone literal `@plant("name")` definitions in the control
factories select those controls and the registry check, including additions
to the corresponding control groups for new definitions. Control removals, changes
to shared or table-driven definitions, and other gate logic changes require the
full gate. Lockfiles, build configuration, the native shim and shared gate
entry points also require the full gate.
The validator
matrix's many scratch rebuild controls also run in the full gate when its main
module changes.

Run the full gate detached against the exact candidate before landing. A failure
blocks the next merge. Pass the candidate commit and a result file. The gate
clones the source with `--no-local` into a new work directory,
checks out the commit detached and enters that clone's pinned shell. The source
defaults to this checkout and the work directory defaults to a fresh directory
under the system temporary directory.

```sh
nix develop --no-update-lock-file --command python3 -I tools/gate.py full \
  --frozen HEAD --source . --work ./frozen-checkout --result ./full-result.json
```

The full command exits 0 only if the gate passed. It writes the JSON result
atomically, including on setup or gate failure. The result records the schema
version, commit, tree, source, UTC start and end, wall time, stage outcomes and
times, planted-control summary, gate exit, overall result and peak cgroup memory
in bytes when available. The output streams as it runs.

`tools/gate.sh` with no arguments runs the full gate in the current checkout.
The full gate validates the locks, builds all targets and runs all case suites,
regeneration checks, conformance checks, and planted controls in isolated copies.
The repository-wide declaration walk and both kernel replays run in the full gate.

See [the trust boundary](docs/trust-boundary.md), [the library inventory](docs/libraries.md)
and the conformance records for [ceremony verification](conformance/offline-ceremony-verifier.yml),
[transaction group validation](conformance/transaction-group-validator.yml) and
[the revision-5 node](conformance/minimal-node.yml).

## License

Licensed under either of

- the MIT license ([LICENSE-MIT](LICENSE-MIT)), or
- the Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE)),

at your option (`MIT OR Apache-2.0`).
