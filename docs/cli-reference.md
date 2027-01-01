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

`btc-policy-node --help` prints the usage and exits 0. Invalid argument lists print it on
standard error and exit 2.

```text
Usage: btc-policy-node --help
       btc-policy-node --ceremony DIR [--allow-weak-kdf] [--allow-durable-config]
       btc-policy-node --endorse DIR FILE [--pilot-mainnet]
       btc-policy-node --start DIR FILE [--pilot-mainnet]
```

A guardian is one process, from its ceremony to its end. `--ceremony DIR` is that process. It
draws a 256-bit parent secret from the system's random generator into locked memory, derives
its signing key and its channel key, reads the Normal PIN and the Duress PIN as two lines on standard input (a
terminal suppresses echo) and hashes them into two PIN slots it keeps in locked memory. It prints the
public bundle, `{"parent_pubkey", "signing_pubkey", "channel_pubkey"}`, writes the
same to `DIR/bundle.json`, and then answers requests on the owner-only Unix socket
`DIR/ceremony.sock`. No private key and no PIN slot is ever written anywhere, and the process
allows no core dump. `DIR` must be an owner-only (0700) folder on tmpfs or ramfs. `--allow-durable-config`
permits another filesystem, for throwaway test guardians only. The guardian then prints one
warning for the folder and one for each configuration it opens there, on standard error.

`--endorse DIR FILE` and `--start DIR FILE` are requests to the guardian running in `DIR`; the
command prints its answer and exits with its status. On `--endorse` the guardian checks the
public unsigned template, which must be its own entry and hold no credential, and returns the endorsement signed with the
key it holds. On `--start` it loads the configuration `FILE`, runs the startup checks, binds
its listener and claims the configuration generation. It then removes the ceremony socket
and serves in the same process. A start its checks refuse leaves the
guardian waiting for another request. [Operator guide](operator-guide.md#2-start-each-guardians-ceremony)

A configuration with `network = "bitcoin"` exits 135 at start and at endorsement unless the
request carries `--pilot-mainnet`. The built-in test signer of the operator kit has no such
setting: it never signs for `bitcoin`. `--allow-weak-kdf` hashes the PIN slots at a cost below the production floor and is
for throwaway test guardians only. The ceremony then prints one warning on standard error, and the
guardian takes no `bitcoin` configuration (exit 149).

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
are in the node reference. [Node reference](node.md)

### Node configuration and keys

The configuration reader checks the vault descriptor, roles, timing and policy bounds, the
chain backend and the channel manifest. It reads the TOML subset used by node configuration
files. Assignments use bare keys, single-line strings, decimal integers and flat arrays. The
required tables are `chain_backend`, `channel` and `[[channel.nodes]]`. The optional tables are
`pin_attempt_budget`, `escape_operator` and `read_auth`. Duplicate keys, duplicate tables and unknown keys
are fatal. The file holds at most 262,144 bytes. An integer the manifest seals is at most 2⁵³ − 1.

The file holds no secret of the guardian's own: no key, no key-derivation input and no PIN
slot. A file that names one of the earlier format's keys `node_key_salt`, `node_key_ops`,
`node_key_mem_kib`, `pin_normal_hash` or `pin_duress_hash`, or holds a `[[pin_slots]]` table,
exits 138 with the key's name.

Required top-level keys are `listen_port`, `descriptor`, `allowlist`, `escape_descriptor`, `max_derivation_index`,
`hold_secs`, `max_commitment_age_secs`, `duress_delay_secs`, `hot_max_per_tx`, `hot_max_per_window`,
`hot_window_secs`, `protocol_version`, `network`, `policy_version` and `coordinator_auth_pubkey`.
Protocol version is 5. The configuration
recognizes bitcoin, signet and regtest. The regtest evidence includes loopback, routable
addresses between network namespaces, and five KVM guests on one host.

The six timing values (`hold_secs`, `duress_delay_secs`, `epsilon_secs`,
`combine_slack_secs`, `delivery_horizon_secs` and `max_commitment_age_secs`) are node-local.
They sit outside the sealed manifest hash, and so does the PIN attempt budget. Each node checks their ranges
at startup and shows them when it endorses a template. It starts only on the template that it endorsed last,
with nothing but the credentials and the endorsements filled in (exit 148).
`duress_delay_secs` is at least 1: with no delay the vault would lock in front of
the coercer. A guardian has no default for it or for `hold_secs`. `ceremony assemble` writes 21600, six hours, for
each that its input leaves out.

| Optional top-level key | Default |
| --- | --- |
| `combine_slack_secs` | 180 |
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
the sealed key in the handshake names the far end. [F74 wire profiles](f74-wire-profiles.md)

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
`getrandom`. [PIN slots](node.md#pin-slots)

`[escape_operator]` names the escape wallet that may receive a below-floor Escape parent for
this vault. It is for test networks: with `network = "bitcoin"` startup exits 147. It takes a numeric `recipient`, `credential_hex` (64 lowercase hex characters, a
32-byte secret) and an `endpoint` that is `127.0.0.1:<port>` or a routable `host:port`.
A routable endpoint also takes `tls_pubkey_hex`, the 64 lowercase hex characters of the
Ed25519 public key in the wallet's TLS certificate. The key is required with a routable
endpoint and refused with a loopback one (exit 119). The wallet must prove the credential,
which is never sent, before the node gives it a parent. A node with an escape operator must
have `delivery_horizon_secs` below `combine_slack_secs`, or startup exits 118: the export
runs strictly past `T + delivery_horizon_secs` and no later than `T + combine_slack_secs`.
[Escape operator export](node.md#escape-operator-export)

`[read_auth]` and the top-level `listen_addr` are optional and apply to a routable manifest
only. With a loopback manifest either one exits 128. `[read_auth]` takes one key,
`bearer_hex`: 64 lowercase hex characters, a 32-byte secret that authorizes `GET /pending`,
`/events` and `/healthz` and nothing else. Startup exits 127 when it repeats the coordinator
auth key, a PIN, a PIN slot verifier or the escape operator credential.
`listen_addr` is the `host:port` the listener binds. Its port must equal `listen_port` and
its host is `0.0.0.0`, `[::]` or a routable IP literal. Without it the listener binds the
host of the node's own first endpoint, and the first address of that host when it is a name.
A pinned host name of the node's own that resolves to nothing at startup exits 130.

The parent secret is drawn once, at the ceremony: 32 bytes from `getrandom` into a locked
allocation, drawn again if they are zero or not below the group order. The signing key is its
unhardened BIP-32 child `/0/0` under one public chain code, the SHA-256 of
`btc-policy/guardian-chain-code/v0`. Each step overwrites the key before it in that allocation, so
the parent secret is gone before the bundle is printed. If BIP-32 calls a child invalid, the
guardian draws a new parent secret. Whoever takes a signing key can compute its parent, which has
no other use. The signing and channel scalars are held in locked allocations for the life
of the process. At a start the guardian checks the manifest hash and endorsements, that its
signing key is a member of the vault descriptor and is its entry's, its channel key and its
local endpoint.

### Chain backend

Startup requires a numeric 127.0.0.1 RPC endpoint and checks chain identity, download status, the
synced transaction index and incremental relay fee in that order. A failing check exits 120. Without
a wallet the guardian warns and serves from a scan and a walk of new blocks. [Vault
cache](node.md#vault-cache) The test shell supplies Bitcoin Core 31.1.0. The client posts directly
and refuses redirects. Every read has one 60 second deadline, except a scan, a wallet load and a
wallet import, which run for as long as they advance. It checks transaction bytes, txids, block
headers and merkle roots locally. Core supplies previous outputs, active membership, mempool state
and acceptance policy. Every transaction handoff to Core goes through the node's poison guard.

### Listener and one-shot startup

The configuration inode holds `user.btc-policy.lockdown.v1` and
`user.btc-policy.generation.v1`. Load creates the latch empty or adopts the existing value.
Startup binds the listener, claims the generation with a create-only write, starts the
deadline thread and the release and watch drivers, and only then accepts. A second start on
the inode exits 123, including through a hard link. Lockdown publishes the volatile
latch before it writes and syncs the attribute; a failed write still keeps the latch closed.
The listener admits at most 128 connections and reads at most 16 KiB of headers, which must be
complete five seconds after the connection arrived.

A loopback manifest gets a plaintext listener on `127.0.0.1`, with unauthenticated reads. A
routable manifest gets a TLS 1.3 listener and no plaintext one. It serves a connection only
if the connection arrived at one of the node's own pinned endpoints. It keeps 32 of the 128 places
for connections from the other members' pinned addresses ([Places](node.md#places)). It drops a `/channel`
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
| 75 | `backendAddress` | invalid chain backend RPC socket address | Set `rpc_addr` to the address of the node's own Bitcoin Core as an IP literal in canonical spelling and a port from 1 to 65535: `127.0.0.1:8332` or `[fd00::9]:8332`. A host name is refused. |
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
| 102 | `durableStorage` | configuration filesystem must be tmpfs or ramfs | Put the ceremony folder and the file on tmpfs or ramfs, such as a folder under `/dev/shm`. Only a throwaway test guardian may have `--allow-durable-config`. |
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
| 145 | `oversized` | a configuration or template holds at most 262144 bytes | Take the template from the ceremony again. |
| 146 | `duressZero` | duress delay must be at least one second | Set `duress_delay_secs` to at least 1 in the ceremony's `policy`, the same on every guardian. |
| 147 | `operatorMainnet` | escape operator is for test networks only | Leave `escape_operator` out of the ceremony of a `bitcoin` vault. Its Escape has only its own fee. |
| 148 | `unendorsed` | a value other than a credential differs from the template this guardian endorsed last | Find out who changed the file, or the ceremony's folder, after the endorsement. If the change is wanted, have this guardian endorse a template with the new values, then start again. |
| 149 | `mainnetOverride` | network bitcoin takes no guardian whose ceremony had a test override: a weak PIN digest cost or durable storage | Hold the ceremony again without `--allow-weak-kdf` and `--allow-durable-config`. |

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
       btc-policy-operator ceremony assemble --spec FILE --out DIR [--allow-shared-parent]
       btc-policy-operator ceremony seal --assembly DIR [--allow-shared-parent]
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
       ceremony assemble shows the recovery timelock and writes nothing before you type the line that it names.
       TRIGGER is duress, compromise, patch, dead-node, key-change, forgotten-pin, lost-recovery-key.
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
| `ceremony assemble`, `ceremony seal` | Build the five public artifacts and one secret-free template per guardian from public values only, and `wallet-policy.json` when the input has `"wallet_policy": true`. `assemble` first takes your [confirmation of the recovery timelock](operator-guide.md#3-assemble-endorse-and-seal) on standard input. [For hardware signers](operator-guide.md#3-assemble-endorse-and-seal) |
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
