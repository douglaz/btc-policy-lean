# Regtest federation

`tests/regtest/run.sh` builds and installs `btc-policy-node` and `btc-policy-verify`, then
runs five fresh 3-of-5 vaults against five Bitcoin Core 31.x regtest daemons, one per signer.
It enters the pinned development shell when needed and needs unprivileged user namespaces.
The run takes about five minutes and ends with `federation: PASS` and exit 0.

```sh
tests/regtest/run.sh
```

Every key is disposable. Vaults, configurations and chains live on a private tmpfs, and the
run owns private PID, mount and network namespaces. Every daemon, node and forwarder dies
with it, and the ports never meet the host's.

## Topology

- **Backends.** Signer `i` of every vault uses its own `bitcoind` `i` (`chain_backend`).
  The daemons form a full loopback peer mesh (`addnode`). The harness mines on daemon 0 and
  waits for every daemon to reach the new tip. Before mining it also waits for every pooled
  transaction to reach every daemon that is up.
- **Island.** Signer 4 and daemon 4 run in a nested network namespace. Their only links to
  the rest are TCP forwarders on the same port numbers in both namespaces: the four peers'
  channel ports and P2P ports outward, and signer 4's channel port and daemon 4's RPC port
  inward. The harness can cut and heal a vault's channel forwarders.
- **Timing.** The node-local timing matches the journey: Hold 15 s, Duress delay 12 s,
  combine slack 30 s, delivery horizon 5 s, epsilon 0.
- **Recovery lock.** The vaults use the canonical BIP68 lock `0x00400000 | 4` (2,048 s)
  instead of the 180-day default, so the run can mature it. Chain time moves forward by
  `setmocktime` on the miner, and every peer accepts blocks less than two hours ahead.
- **Relay floor.** Every daemon keeps a 2 sat/vB relay floor, above the sealed 1 sat/vB
  Escape floor.

## Scenarios

| Vault | Steps | Checked outcome |
| --- | --- | --- |
| A | Setup | `btc-policy-verify` accepts all five sealed sets. Each guardian reports its vault's setup attempt. |
| A | Normal Hot spend | Carrier reaches all five `/pending`; nothing in any mempool before the Hold; 3-of-5 witness mined and synced on all five daemons; `/pending` clears everywhere. |
| A | Checked Refresh | `REFRESH_SUBORDINATED` while the Spend pends; after coin-age maturity a PIN-less Refresh opens with no Hold and is mined on all five; a second Refresh of the new coin gets `REFRESH_TOO_SOON` (new coin age). |
| A | Duress, silent prefix, Lockdown | Duress pair matches the Normal prefix on `/pending`, `/events`, `/healthz` and `/sign` on all five before `T`; then Lockdown and `FRAUD_SUSPECTED` on all five. The standalone Escape enters a mempool inside `[T, T + slack]` and is mined. |
| A | Backend outage | Daemon 4 is killed before `T` while node 4 is unlatched. Node 4 must latch by `T + 3 s` and answer `FRAUD_SUSPECTED` during the outage. The other four backends confirm the Escape, and daemon 4 confirms it after restarting and resyncing. |
| B | Wrong credential | The escape operator's listener proves another credential for at least two sessions. The node sends it no parent. Once the listener proves the configured credential, it takes the exact parent inside the same window. |
| B | Invalid package | An underpaying child makes `submitpackage` report a relay-fee refusal for each exact transaction, and neither transaction enters a mempool. |
| B | CPFP package | Parent below standalone relay (`testmempoolaccept`), child signed with the escape key; `submitpackage` accepts both; mined and synced on all five. |
| C | Refused-but-staged freeze | `HOT_BUDGET_EXCEEDED` under the Duress PIN stages, arms and freezes a due Hot. No transaction enters a mempool through the combine window. The guardian latches Lockdown. A replacement at the same endpoint refuses to endorse the dead guardian's vault. |
| R | Recovery before the lock | Every daemon refuses the cold 2-of-3 Recovery with `non-BIP68-final`. |
| R | Recovery after the lock | The same signed transaction is broadcast after chain time passes the lock and confirmed on all five. Every watchtower posts a `RECOVERY_PATH_SPEND` alert for the spent outpoint and Recovery txid. |
| R | Unavailable signers | A below-floor Duress pair is armed by all five, then nodes 2–4 are killed before `T`. Nodes 0 and 1 latch at `T`, but no Escape reaches a mempool or the operator; Recovery then rescues the coin and the survivors post the alert. |
| D | Stale envelope | An authenticated envelope 400 s old answers HTTP 400 `STALE_TIMESTAMP` and adds one `CHANNEL_FRESHNESS_REJECT` diagnostic. |
| D | Partition | The forwarder observes a failed connection to node 4 while the Carrier reaches nodes 0–3. After the links heal, a retry delivers it. The Hot is then mined after its Hold. |
| D | Minority crash | Nodes 3 and 4 get `SIGKILL`. The other three spend through the Hold. Each replacement refuses to endorse the configuration. |
| D | Quorum loss | Node 2 dies in the Hold of a Hot the three accepted; nodes 0 and 1 keep it past its fire time with no broadcast; cold Recovery rescues the coin and the survivors post the alert. |

## F22 audit

`tests/regtest/f22.sh` runs the same binaries in the same kind of private namespaces against
one regtest daemon. It runs 30 interleaved Normal and Duress pairs, each arm on a fresh
3-of-5 vault, and production-Argon2id verification pairs. It fails if any
measured length differs before `T` or if a latency test returns p < 0.001.
[F22 empirical report](f22-empirical-report.md)

```sh
F22_RAW_OUT=/tmp/f22-raw.json tests/regtest/f22.sh
```

`F22_TRANSPORT` picks the manifest form. With `mtls`, the default, every signer runs on its
own host of the multi-host topology below and every exchange runs over TLS 1.3. A Carrier is
then measured as the byte counts of its connection in each direction, captured where the
hosts meet. With `loopback` the audit runs the plaintext loopback form, where the capture
reads each Carrier and ties it to its signed request.

## Multi-host regtest

`tests/regtest/multihost.sh` builds and installs the same two binaries and runs five fresh
3-of-5 vaults whose manifests pin routable endpoints. It needs unprivileged user namespaces
and ends with `multihost: PASS` and exit 0.

```sh
tests/regtest/multihost.sh
```

### Hosts

- **Bridge.** The run's private network namespace holds one bridge at `10.25.0.254/24`. That
  address is the harness: the coordinator, the escape wallet and the capture point.
- **Hosts.** Hosts 0 to 4 are nested network namespaces at `10.25.0.1` to `10.25.0.5`, each
  joined to the bridge by one veth pair and each with its own loopback. Host `i` runs signer
  `i` of every vault and `bitcoind` `i`. The daemon's RPC listens on the host's loopback and
  its P2P port on the host's routable address, so the backend mesh crosses the bridge too.
- **Signers.** Each manifest seals one endpoint per signer, `10.25.0.<i + 1>:<port>`. Signer
  4 sets `listen_addr` to the wildcard address. The others bind their sealed endpoint. Each
  signer receives its own read credential into memory during setup with `read_auth = true`.
- **Endpoint forms.** Each host also has the unique local address `fd25::<i + 1>`, and the
  run's own hosts file names `node2.vault.test` as host 2's IPv4 address and
  `node3.vault.test` as host 3's IPv6 address. It is the only name source in the run's mount
  namespace. Vault M seals `[fd25::1]` and `[fd25::2]` for signers 0 and 1, those two names
  for signers 2 and 3, and `10.25.0.5` for signer 4, which listens on `[::]`.
- **Callers.** The harness holds a certificate bound to each vault's coordinator key, and
  builds others to probe the listener: one bound to a member's channel key, one bound to a
  key the manifest does not seal, one with no binding and no certificate at all.
- **Unplugging.** The harness takes a host off the network by setting its bridge port down.
- **Timing.** Vaults A and R keep the journey's timing. Vault B leaves the export window to
  the node's defaults. Vaults D and E use Hold 50 s and Duress delay 45 s, which leaves room
  before `T` for a delivery to the unplugged signer to be given up. Vault M uses Hold 35 s.

### Scenarios

| Vault | Steps | Checked outcome |
| --- | --- | --- |
| all | Ceremony | `btc-policy-verify` accepts all six routable sealed sets. |
| A | Route admission | `/channel` from anyone but a member's certificate, and `/sign` from anyone but the coordinator's, is closed with no response inside two seconds although the request's body was never sent, with or without the read credential. The same request from the right certificate is not closed in that time. A connection to signer 4's loopback address, which the manifest does not pin, is not served. |
| A | Members' share | The harness holds as many silent connections to signer 4 as it lets in and replaces each one that is closed. It never holds more than 96, and signer 4 meanwhile answers a member's request from each of the four other hosts. |
| A | Wrong sender | Member 1's certificate carrying an envelope signed and named by member 2 gets HTTP 400 `UNKNOWN_SENDER`. Member 1's own stale envelope passes that check and gets `STALE_TIMESTAMP`. |
| A | Unauthenticated reads | On all five signers and all three read routes, a caller with no credential, a random bearer, another signer's bearer, the right secret under the `Basic` scheme, a member's certificate, a certificate bound to an unsealed key and an unbound certificate all get byte-identical replies: HTTP 401 with no body. |
| A | Read credential | Each signer's bearer reads all three routes, and the replies match the coordinator certificate's apart from the heartbeat. |
| A | Hot, Refresh, Duress, Lockdown | The journey's Hot spend, Refresh, silent Duress prefix, Lockdown and standalone Escape, with every request and Carrier over TLS 1.3. Under Lockdown the unauthenticated 401 is the same bytes as when idle, and the bearer still reads. |
| B | Default export window | The configuration sets neither `combine_slack_secs` nor `delivery_horizon_secs`. A below-floor Escape is exported over TLS 1.3 to the escape wallet at the harness address, pinned by `tls_pubkey_hex`, inside `(T + 60, T + 180]`. The wallet's child and `submitpackage` follow as in the loopback run. |
| R | Recovery | The cold 2-of-3 Recovery is refused before its lock and mined after it. |
| D | Peer outage, Normal PIN | Every signer starts with a clear peer report. Host 4 is unplugged, a Spend is accepted and a Refresh that expires in fifteen seconds is refused as subordinated. Signers 0 to 3 then report member 4 `ok: false` with `failing_since` inside the outage, and report each other clear. After the host is plugged in again every report clears and the Hot is mined after its Hold. |
| E | Peer outage, Duress PIN | The same outage on the same schedule under the Duress PIN. Before `T`, `/healthz` with its raised report, the `/pending` count and `/events` on signers 0 to 3 equal the Normal run's, apart from the heartbeat, the commitment ID and the second the report rose. The unauthenticated 401 is the same bytes while armed and after Lockdown. |
| M | Endpoint forms | Every signer gives the same empty 401 as vault A's, its bearer reads, and the route admission rules hold on a signer pinned by an IPv6 literal and on one pinned by a name. Signer 4 serves no connection that arrives at its IPv6 address or at either loopback address, and beside the same crowd it answers the host that the manifest pins by a name. A Spend sent to signer 0 is pending on all five. Each signer is then sent a Refresh that expires in twelve seconds, and six seconds after that expiry no signer reports a peer failing. The Hot is mined after its Hold with a 3-of-5 witness. |
| none | Poisoned listener | The test binary's fault worker runs on host 0's routable address behind the same TLS listener. Before and after it poisons itself, the unauthenticated 401 is the same bytes, the drops on `/sign` and `/channel` hold, and the coordinator's certificate and the read credential read the poisoned answers. |

### Wire capture

A packet socket reads every IPv4 TCP frame once, where a host hands it to the bridge or where
the bridge's own address sends it, for every signer port and the escape wallet's port. The
run fails if the capture dropped a frame. After the last vault the harness rebuilds each
connection's two byte streams and checks:

- each direction of each connection is a TLS 1.3 flight: one plaintext hello, then only the
  compatibility `change_cipher_spec` and encrypted records, with a ServerHello that selects
  TLS 1.3;
- no stream contains `HTTP/1.1`, `payload_b64`, `coord_sig`, `commitment_id`, the base64
  PSBT magic, `Bearer `, either PIN of any vault, any signer's read credential, any wallet
  ID or manifest hash, or the escape operator credential;
- connections were seen on all 20 directed signer-to-signer links and on the export link.

The positive control is one plaintext `GET /healthz` with a random marker header, sent to a
signer's TLS port at the start of vault A. The node gives it no HTTP answer. The capture must
find exactly that request as its one unsealed, readable connection, which shows that it
reads these links and that the checks can fail.

## What the run does not cover

- Paired Normal-vs-Duress timing and byte measurement (F22) is covered by the separate audit above.
- The stale envelope is signed by the harness with the disposable channel key. It stands in
  for a message delayed past the 300 s window, which a live delay would need five minutes to
  show.
- The partition cuts one node's channel links. Backend peer links stay up.
- Peers keep `minrelaytxfee` for a parent that is not TRUC, so the 1p1c package stays on the
  daemon it was submitted to until it is mined. Only the block reaches the others.
- Poison has no external trigger. The `s25-state` and lifecycle fixtures inject it, and
  `tests/node/tls_checks.py` checks a TLS listener before and after an injected fault, on
  loopback in the gate and on a routable host in the multi-host run. Both use the test
  binary's fault worker. Neither run poisons an installed node.
- The multi-host run uses network namespaces of one kernel on one bridge. The separate
  [VM drills](../deploy/pilot/README.md) exercise five KVM guests on one physical host,
  including simulated packet loss and delay. Separate physical machines, public links
  between guardians and address translation are outside these tests.
- The capture reads IPv4 frames. Vault M's IPv6 links are shown by what crossed them: the
  Spend pending on every signer, the released Hot and the clear peer reports. Their bytes
  are not inspected.
- Host names come from a hosts file. No name server is exercised.
- The capture searches for byte strings the harness knows. It is not a proof that a
  ciphertext reveals nothing; lengths and timing are the F22 audit's subject.
