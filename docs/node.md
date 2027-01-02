# Revision-5 live node

`btc-policy-node` serves one configuration generation of one member of a revision-5
(Protocol v2) vault federation. The sealed manifest pins the members' endpoints in one of two
forms. With loopback endpoints the federation runs on a single machine in plaintext. With
routable endpoints (IPv4 or IPv6 literals, or static host names) every connection to a node
runs TLS 1.3 with both ends authenticated. The Bitcoin Core address is numeric. Use loopback or a private or encrypted network. The node holds
one `S25Core` state and steps it through thin adapters for
HTTP, the authenticated channel, its clocks and Bitcoin Core. The conformance record maps
each specification requirement to the runtime assertions, planted controls and theorems that
check it against specification commit
[`70ce6fa`](https://github.com/douglaz/btc-policy-spec/tree/70ce6fa5a927a4f05b328646af5bedc0f8cd76e1).
[Node conformance record](../conformance/minimal-node.yml)

## Build and run

Use x86-64 Linux, the pinned flake and a detached checkout of the revision under test. The
build is self-contained Lean 4 plus the `secp-shim` package under `c/`. The node also links
the pinned OpenSSL.

```sh
nix develop --no-update-lock-file --command lake build btc-policy-node btc-policy-verify
```

Install `btc-policy-node` with mode 0755 and start it on its guardian host.

```sh
btc-policy-node --endpoint 127.0.0.1:18500 --backend 127.0.0.1:18443
```

Type the local Core credential on standard input. If an escape operator is configured,
start with `--escape-credential` and supply its credential on the second line. The guardian
binds the listener, draws its keys, checks Core and displays a one-use pairing code.

Before serving, the listener speaks TLS 1.3 on every endpoint form, including loopback.
The coordinator pins the Ed25519 key in the displayed code before sending a request. The
guardian's first valid pairing binds the coordinator auth key for its process lifetime.
The coordinator proves that binding again on each connection. The guardian answers
`/setup/pair`, `/setup/endorse`, `/setup/prepare` and `/setup/start` in this phase.

The guardian checks and displays the canonical public configuration and its check code
when endorsing. It takes the PINs only in a preparation for the last endorsed configuration.
The entitled coordinator can try another endorsement or preparation until start. A preparation
that reaches validation and fails clears the last ready attempt. A correct start makes the
process serve on the same listener. For routable endpoints it presents a fresh TLS identity
bound to the sealed channel key. The setup routes then answer 404.

[Configuration and host inputs](cli-reference.md#node-configuration-and-keys) ·
[Setup walkthrough](operator-guide.md#3-set-up-the-vault)

## HTTP routes

All five routes share one HTTP listener. The coordinator signs `/sign` requests, and the
peer envelope authenticates `/channel`. Bodies use `application/json`. An unknown path gives
an empty 404 and a wrong method an empty 405. The listener admits 128 connections and reads at
most 16 KiB of headers. The header must be complete five seconds after the connection arrived, and a
`/sign` or `/channel` body five seconds after its read starts. Each connection carries one request. Only `/events` takes a query: on another path any
`?` answers 404. A `GET` ignores a request body, whatever its size, and the connection closes after
the response.

Under the loopback form the listener is plaintext on `127.0.0.1`, and the three read routes
answer any local caller. Under the routable form it is TLS 1.3 only, and the caller's
certificate decides what is served. [Routable listener](#routable-listener)

| Method | Path | Behavior |
| --- | --- | --- |
| POST | `/sign` | Submit a tagged Spend (`spend`, `escape`, `pin`, `nonce`, `expiry`, `policy_version`, `coord_sig`) or a PIN-less Refresh (`refresh`, `nonce`, `expiry`, `policy_version`, `coord_sig`). The coordinator signs the revision-5 digest of the canonical fields. HTTP 200 carries `accepted` (`commitment_id`, `first_seen`, `remaining_secs`) or `refusal` (`code`, `check`, `detail`). Oversize returns 413 before the body is read, malformed input 400, a finalized input or a witness script other than the sealed one included, and an unfinished body 408. Two signing permits govern jobs; saturation returns 429. A 408 can leave its job running and holding its permit. |
| POST | `/channel` | Receive a padded revision-5 envelope from a peer: a relayed coordinator request or one partial signature. A poisoned node answers 500 before parsing. The receiver checks the envelope, freshness, replay and quota, then the canonical inner payload. Replies carry `ACCEPTED`, `REJECTED` with a reason, `UNKNOWN_CANDIDATE`, or `RATE_LIMITED` with a retry interval. |
| GET | `/events` | Pull the retained alerts after `since=<u64>`. The response carries `alerts` and the highest assigned `cursor`. The read takes the alert queue's own lock and never the sign lock, so a running signature does not delay it, and a poisoned node still answers. |
| GET | `/healthz` | Read `serving`, `locked_down`, `last_deadline_tick`, `setup_attempt`, `vault_wallet_serving`, `vault_chain_sync` and `history_used`. The heartbeat is a nondecreasing Unix-time bucket of ten seconds. `setup_attempt` is the hash of the attempt accepted by this process. `vault_wallet_serving` is `true` while the node's own watch-only descriptor wallet serves its vault reads. `vault_chain_sync` says whether the vault's coins are known at the chain tip, which Automatic Escape needs. [Vault cache](#vault-cache) `history_used` is the highest of 0, 50, 80 and 95 percent reached by committed Spend and Refresh charges at any of the five history ceilings. Under the routable form the reply also carries `peers`. |
| GET | `/pending` | Read the unsettled Spend commitments still before their expiry, as sorted lowercase IDs. A concurrent snapshot receives 429; a poisoned node 500. |

With matched inputs and delivery, the core gives equal public observations for the Normal
and Duress PIN before the first cutoff. The live journey compares the three read routes and
`/sign` before `T`.

## Routable listener

A routable manifest gets no plaintext listener. The listener binds the host of the node's own
first endpoint, or the startup argument `--listen-addr`, and serves a connection only
if it arrived at one of the node's pinned endpoints: a pinned literal's address, or an
address a pinned host name resolved to at startup. Every process holds a fresh Ed25519 TLS
key in a self-signed certificate that its sealed channel key has signed. No certificate
authority, trust store or name is involved: a certificate counts for what a sealed key signed
and for nothing else. The parameters, the certificate fields and the vectors are in the wire
profiles. [F74 wire profiles](f74-wire-profiles.md)

A connection has five seconds from its arrival for the handshake and the request header together. One
that has not finished its handshake by then is closed with no response, and one whose header is late
gets HTTP 408. After the handshake the node knows the caller as one member, as the
coordinator, or as neither.

- **`/channel`** serves a caller whose certificate is bound to a member's channel key. The
  envelope's `sender` must be that member, or the reply is `REJECTED` with `UNKNOWN_SENDER`.
  The envelope signature, freshness, replay and quota checks follow as on loopback.
- **`/sign`** serves a caller whose certificate is bound to the coordinator auth key. The
  request's `coord_sig` is checked as on loopback.
- Any other caller of those two routes is dropped: the node closes the connection without a
  response once the request line names the path, before the method check and before any
  header or body byte after that line is read.
- **`/pending`, `/events` and `/healthz`** answer the coordinator's certificate, or any caller
  whose request carries exactly one `Authorization: Bearer <bearer_hex>` header matching the
  credential provisioned during setup. Every other read gets HTTP 401 with an empty body. The check runs
  before the read handler, so the answer does not depend on PIN class, arm state, Lockdown or
  poison, and it takes neither the sign lock nor the `/pending` snapshot permit. A member's
  certificate alone does not authorize a read.

The read credential opens the three read routes only. A caller that presents it on `/sign`
or `/channel` without the right certificate is dropped like any other. The node wipes its
copy of the credential when its serving loop returns.

When the node dials a peer, the handshake completes only if the peer's certificate is bound
to the channel key the manifest seals for that peer, so a Carrier or a partial is written to
no one else. Every outbound TLS link is registered with the poison guard before its first
packet.

### Places

The node gives each connection a place when it arrives, before the handshake, and the connection keeps
it until it closes. Anyone may take one of 96 common places. When they are full, a connection from
another member's address takes one of the 32 places kept for the members: each has `⌊32 / (n − 1)⌋`, 16
in a 2-of-3 vault and 8 in a 3-of-5 one. Any other arrival is closed at once.

A member's addresses are the IP literals the manifest pins for it, and what each pinned host name gave
the last time this node looked it up with success. The node looks each name up once at startup, beside
its other work, and again whenever it dials. It never looks one up for an arrival. A name that gives
nothing leaves its member with the common places until a lookup succeeds.

The address gives a place and no authority. A member behind address translation, or one that dials from
a second interface, has the common places only, and so has the coordinator. A loopback manifest keeps no
share: all callers have one address.

### Peer-delivery report

Under the routable form `/healthz` carries `peers`, one row for every other member in node
order: `{"member": 4, "ok": true, "failing_since": null}`. A delivery attempt to a peer that
ends with a channel reply of any kind clears that peer's row. An attempt that ends without
one marks the row unanswered. When a relayed request to the peer is given up at its deadline
while the row is unanswered, `failing_since` takes that Unix second and keeps it until the
peer next replies. `ok` is `true` exactly while `failing_since` is `null`.

The report is fed by transport outcomes only. It carries no request content, and the node
makes no signing, arming, release or refusal decision from it. An operator's poll of
`/healthz` sets the alert threshold.

## Release and timing

A Spend registers its Hot and Escape pair closed, places one Hot reservation and enters
`/pending`. The node answers, then relays the padded Carrier to every peer. Each peer has one
sending worker, which sends that peer's Carriers in order, so no reply waits for a relay and a
silent peer delays only its own rows. The first write that starts enables holder counting, in
the same critical section. A peer that receives the Carrier rules on it and answers once its
own relay has begun. A copy that arrives while that ruling runs is held until then, so every
exchange ends `ACCEPTED` however long the PIN hashes take. The hold lasts at most four fifths
of `per_send_deadline_secs` and covers one copy for each sender. A copy whose wait runs out,
or a second one from the same sender, is answered `RATE_LIMITED`. A wrong PIN in a relayed copy
relays like any other verdict. The back-off of `backoff_schedule` then holds the answer, within
the same four fifths. On `/sign` the whole back-off is taken, and the answer and the relay follow
it. Each attempt tries the
peer's endpoints in manifest order, with a fresh envelope for each and every send bounded by
`per_send_deadline_secs` and the time left. The worker waits the interval a busy peer asked for,
or 1, 2, 5, 10 and then 30 seconds after an unknown candidate or no reply, never past the
deadline plus one second. The release pass sends each queued partial on the same schedule, a
peer's later partials waiting behind its first. Every send checks the
reservation and deadlines before dialing and again at the write fence. The payload stays
charged to the outbox until the last worker wipes the bytes and releases the reservation.
When `t` holders agree, each node makes one holder decision. It opens a pair it accepted
itself, and a Duress PIN arms it.

- **Hot.** After the Hold (`hold_secs` on the monotonic clock) and inside
  `[fire time, min(expiry, fire time + combine_slack_secs)]`, each opened node journals one
  partial per input for every peer and sends it. A node holding `t` valid witnesses in
  descriptor order finalizes, rechecks under its locks and hands the transaction to Core. The
  handoff marks the Hot reservation exposed.
- **Refresh.** PIN-less and born open, with no Hold and no Hot charge. It is refused
  `REFRESH_SUBORDINATED` while any pending Spend is live or a Spend is in flight. Each input's
  confirming block needs a median time at least `refresh_min_interval_secs` before the tip's.
- **Duress.** An armed node releases no new Hot authority. `T` is the earliest Duress
  first-seen time plus `duress_delay_secs`, capped at `fire time − epsilon_secs` for every
  unbroadcast Hot still inside its window, and never before now. At `T` the deadline thread
  latches Lockdown and new `/sign` requests answer `FRAUD_SUSPECTED`. A Carrier staged before
  Lockdown still counts its holders after it, so its Escape can open then. A selected Escape may be
  released inside `[T, T + combine_slack_secs]` under fire-time coverage of the whole vault.
  Core's standalone acceptance authorizes a broadcast; a fee shortfall alone can authorize an
  export to the escape operator.
- **Settlement.** A transaction checked present in the mempool or the active chain clears the
  matching `/pending` entries and ends its candidates.

| Driver | First pass | Later passes |
| --- | --- | --- |
| Deadline | Immediate | Every second from the start, with no backend I/O |
| Release | After one second | One second after completion |
| Watch | Immediate | Ten seconds after completion |

The raw wall clock times refunds and the heartbeat. The effective time, the later of the raw
wall and the coordinator nonce high-water, times ingress, windows and `T`. The monotonic
clock times the Hold. The channel freshness high-water is separate and forward-only.

### Hot caps

`hot_max_per_tx` and `hot_max_per_window` count what a Hot spend takes out of the vault: its
destination outputs plus its miner fee. Vault change is not counted. A spend over the
per-transaction cap is refused `HOT_BUDGET_EXCEEDED`, and a spend that would take the trailing
`hot_window_secs` over the window cap is refused `HOT_VELOCITY_EXCEEDED`. A dust payment with
the largest fee the fee cap allows is charged like any other spend, so fees cannot drain the
vault past the caps.

Each node keeps its own window. The federation as a whole can pass more than one window,
because different spends can be signed by different nodes, but no more than `h / q` windows:
`h` is the number of honest nodes and `q` the number of honest signatures each spend still
needs. With no key extracted a 3-of-5 passes at most 5/3 of `hot_max_per_window` in one
window. With two keys extracted each spend needs one honest signature, and the bound is three
windows. `S25.federationSpendBound` proves it for destination outputs plus fees.

## Escape operator export

A guardian signs its share of the Escape once the signed fee meets `escape_feerate_floor` at the
largest size the finished witness can have. It does not look at Core's fee requirement there, and it
makes no difference whether it has an escape wallet: any peer that has one can use the share
(`DUR-37`).

Once an Escape has its quorum, Core's acceptance check on the exact bytes decides. If Core accepts it,
the node broadcasts it. If Core refuses it only for its fee, and the fee is below Core's requirement at
the exact size, a node configured with `[escape_operator]` hands it to its escape wallet. In every
other case nothing leaves on that pass, and the next pass asks again. The requirement is the larger of
Core's two relay floors, compared in whole sat/kvB (`WTC-15`); without a reading of it nothing is
exported. The node asks for it only for such an export, before it opens the session and again right
before it sends. After the first answer it checks the Escape and its window again, and only then opens
the session. A release pass takes its exports after every candidate's own delivery, so a Core that is
slow to answer this call holds up no other candidate of that pass. It does hold up the exports behind it,
the settlement that ends the pass, and the next pass. The settlement comes last because its own reads
would use up the export's window. The export
happens inside `[T, T + combine_slack_secs]` and strictly after `T + delivery_horizon_secs`, so the
horizon must sit below the slack. With the defaults the window is `(T + 60, T + 180]`. The federation
never submits a below-floor parent itself.

The node and the escape wallet prove to each other that they hold the 32-byte credential, which never
crosses the socket. The guardian reads it from standard input when given `--escape-credential`. Both JSON POSTs use the same HTTP/1.1
connection to the configured `endpoint`. The wallet keeps that connection open after its
session reply and accepts the export only on that connection.

A `127.0.0.1` endpoint is dialed in plaintext. A routable endpoint is dialed over TLS 1.3,
and the handshake completes only if the wallet's certificate carries the Ed25519 key pinned
as `tls_pubkey_hex`. The two-second session deadline then covers the connect and the
handshake as well.

1. `POST /session` carries `wallet_id`, `recipient`, the parent `txid` and a fresh 32-byte
   `challenge`. The wallet answers HTTP 200 with its own fresh 32-byte `answer` and its
   `proof`, within two seconds.
2. `POST /export` repeats those values and the `answer`, and adds the node's `proof`, `vsize`,
   `fee`, `outputs` (index and amount of each spendable escape output) and the exact signed
   parent in `hex`. The wallet checks the proof, then answers HTTP 200 with its `receipt`,
   within five seconds.

Each `proof` and `receipt` is the lowercase hex HMAC-SHA-512, keyed by the credential, of
seven values joined by line feeds: `btc-policy-node escape operator v1`, the
role (`listener`, `node` or `receipt`), `wallet_id`, `recipient` in decimal, `txid`,
`challenge` and `answer`. A wallet should accept each `answer` once.

A listener that returns anything but a valid proof over the fresh challenge is never sent the
parent, and no export is recorded. After the parent is sent, only HTTP 200 with a valid
receipt counts as delivered. Every release pass inside the window tries again with a new
session. `recipient` names the wallet to the node and is covered by every proof.

On a loopback endpoint the exchange authenticates the wallet and does not encrypt, so a
process that can read loopback traffic sees the parent, and one that can reach the real
wallet could relay a session to it. On a routable endpoint TLS encrypts the link and proves
the pinned key before the first request byte, so the parent and the proofs are readable only
by the holder of that key. The exchange still does what TLS does not: it proves both ends
hold the credential, binds the session to this wallet ID, recipient and parent, and makes
each session fresh. Use a random credential: each proof lets its receiver test guesses.

The escape wallet builds one child that spends a parent output and pays its own non-dust
output at no more than its absolute child-fee ceiling, submits parent then child in one Bitcoin
Core `submitpackage` call, and checks both per-transaction results. The call carries `maxfeerate`
0: Bitcoin Core's own bound looks at each transaction alone, and a child that lifts a large parent
passes it on an ordinary rise. Parent and child weigh at most 404 000 weight units together, which
is what Bitcoin Core takes; a heavier package is refused before it is submitted.

`btc-policy-operator escape-wallet serve` is that wallet. It reads the endpoint, the
recipient and the pinned key from the sealed configuration, serves plaintext on a loopback
endpoint and TLS 1.3 under its seeded key on a routable one, where it serves only a caller
whose certificate is bound to a member's sealed channel key, and signs the child with a
Bitcoin Core wallet that holds the escape descriptor's keys. `--max-child-fee` caps the
child's fee in satoshis. The child pays for the size it has once it is signed, so it is signed
again until its fee is enough. An export that would need more at the package feerate is refused
before anything is submitted, and before the wallet is asked for anything when no child
could be small enough. That feerate is the highest of `--package-feerate` and
two values of the wallet's own Bitcoin Core, its mempool minimum and its minimum relay feerate,
read for each export and rounded up to whole sat/vB. It prints one JSON line per event:
`serving`, `session`, `package` or `refused`.
[Operator guide](operator-guide.md#6-the-escape-wallet)

## PIN slots

A guardian holds the Normal and the Duress PIN as exactly two slots in its memory. It builds
them at its ceremony and never writes them anywhere. Each slot has the Argon2id parameters, a
16-byte salt, a 32-byte verifier and a one-byte role mask; nothing in it names a role. The
ceremony draws each salt and the order of the two slots from the system CSPRNG.
[Configuration keys](cli-reference.md#node-configuration-and-keys)

Let `raw` be the 32-byte Argon2id output of a PIN under a slot's parameters and 16-byte
`salt`. A tagged hash is SHA-256 over two copies of the SHA-256 of its tag, then the message.

- `verifier` is the tagged hash `btc-policy/pin-verifier/v0` of `salt ‖ raw`.
- `role_mask` is one byte: the first byte of the tagged hash `btc-policy/pin-role/v0` of
  `salt ‖ raw`, XOR the role. The role is 0 for the Normal PIN and 1 for the Duress PIN.

`raw` is never stored. Without it the mask byte is as good as random under either role.

**Ruling on a PIN.** For every `/sign` PIN the node reads both slots in their order, whatever
the first one says. For each slot it runs Argon2id once, compares the verifier hash with a
fold over all 32 bytes, and unmasks the role byte; it does both whether or not the verifier
matched. An empty PIN is invalid, and so is a PIN that matches neither slot. A PIN that matches
both slots is Duress. Otherwise the matching slot's unmasked role decides: 0 is Normal, 1 is
Duress and any other value is invalid. A ruling therefore runs Argon2id twice for the slots and once for the
Carrier under either PIN, as the labelled format did. The Argon2id output, the joined hash
input and both hash outputs are wiped before the next slot is read, on a match, on a mismatch
and on an error.

**Preparation.** The guardian takes the Normal and Duress PINs over the authenticated setup
interface, checks length and distinctness, hashes them and wipes the plaintext and its buffers.
The two salt draws must differ. Retired keys such as `[[pin_slots]]`, `pin_normal_hash` and
`pin_duress_hash` are refused before the unknown-key check at endorsement.

### What a guardian's memory gives away

The public configuration says nothing about the PINs. The slots live in the guardian's process,
which allows no core dump. Like its keys, the slots' salts, verifiers and role masks are in
native memory locked against swap and left out of a dump. A check copies a salt out for one Argon2id run and wipes the
copy, and it compares verifiers and unmasks the role inside the locked store. The store is wiped
when a preparation is discarded or the guardian ends its serving loop. A process killed by an
unhandled signal does not run cleanup. Before a correct guess the two slots are indistinguishable: both carry the same
parameters, and every other value is random or a hash keyed by an unknown `raw`.

During setup (`MAN-20`), the coordinator reads each PIN into locked pages and writes the JSON
directly into the final locked request buffer. The guardian reads the setup headers and the
preparation body into locked pages. It wipes the headers after parsing, including bytes that a
malformed request puts before the blank line. It decodes the PINs into separate locked buffers and wipes the body after the cheap checks. It wipes the
PINs when hashing finishes or preparation refuses. The Argon2id input and its BLAKE2b padding
are locked while they contain a PIN. The 64 MiB Argon2id matrix holds derived state and is wiped
after use. The locked buffers are wiped before their pages are released.

OpenSSL's TLS read record buffer temporarily holds decrypted request bytes. The shim sets
`SSL_OP_CLEANSE_PLAINTEXT` so OpenSSL clears those bytes as it hands them to the caller. On
write, the shim passes the locked buffer to `SSL_write`; OpenSSL constructs and queues
encrypted records in its own buffers. The program does not lock OpenSSL's allocations or
control the lifetime or wiping of any plaintext scratch space internal to the TLS library.

The format removes the label. It does not stop offline guessing. Whoever reads a guardian's
memory, through a hibernation image, a snapshot of its virtual machine or a privileged process on
its host, can test PIN guesses against a slot with no attempt budget,
at one Argon2id run and one SHA-256 pass for each guess. A correct guess gives the PIN and,
through the role mask, its role, and with it the role of the other slot. Such a reader also
holds the guardian's key.

A guardian hashes both slots with Argon2id v19, 3 passes, 65,536 KiB and 4 lanes;
`--allow-weak-kdf` lowers that for throwaway test guardians
only: every ceremony it lowers prints one warning on standard error, and its guardian takes no `bitcoin`
configuration. Each guess in flight holds 64 MiB. Measured with `argon2-cffi`
25.1.0 (the reference C implementation) on an Intel Core i9-14900HX, over 30 seconds a row:

| Arrangement | Guesses per second | Memory |
| --- | ---: | ---: |
| One guess at a time on one thread | 9.8 | 64 MiB |
| One guess at a time on four threads | 22.5 | 64 MiB |
| Eight guesses at a time, one thread each | 54.2 in all, 6.8 a thread | 512 MiB |

The machine carried other work during the measurement, and an earlier run under heavier load
gave 6.3, 17.2 and 38.8. An idle machine is somewhat faster than either.
The protocol fixes no PIN length or alphabet: `/sign` takes a PIN of up to 64 bytes. The
time to try every PIN of a given shape against one slot, at those rates, is:

| PIN shape | PINs | One thread | Eight guesses at a time |
| --- | ---: | ---: | ---: |
| 4 decimal digits | 10⁴ | 17 minutes | 3.1 minutes |
| 6 decimal digits | 10⁶ | 28 hours | 5.1 hours |
| 8 decimal digits | 10⁸ | 118 days | 21 days |
| 12 characters of `a`–`z` and `0`–`9` | 4.7 × 10¹⁸ | 1.5 × 10¹⁰ years | 2.8 × 10⁹ years |

A uniformly drawn PIN falls after half that time on average, and breaking either slot is
enough to learn which one is the Duress PIN. These are figures for one laptop processor.
An attacker with more cores, graphics cards or rented machines is faster, and none of that
is measured here. A short numeric PIN does not survive a read of one guardian's memory. Only
a PIN with enough entropy does, and the format cannot supply that.

Whoever can write a guardian's memory can also swap its two roles without knowing a PIN, by
flipping the low bit of both masks.

## One-shot state and poison

The start consumes the setup interface permanently. The guardian's signing key and its
Lockdown latch, candidates, journals, relays and alerts die with the process. A replacement
guardian draws other keys and cannot endorse the old member's configuration.

An internal fault inside a locked section poisons the node. Poison sets the latch without
taking a lock, aborts every connection whose write has started, and freezes the heartbeat
beside `locked_down: true`. `/pending` and `/channel` then answer 500, `/events` and `/healthz`
still answer, and no further bytes
reach a peer, Core or the escape operator after `poisonLatch` returns. The public routes
expose no poison trigger.
[Trust boundary](trust-boundary.md#revision-5-node)

## Cumulative regtest journey

`tests/node/journey.sh` builds and installs `btc-policy-node`, `btc-policy-verify` and
`btc-policy-operator`, then drives four fresh 5-node vaults against one Bitcoin Core regtest. It enters the pinned
development shell when needed and needs unprivileged user namespaces. Every vault,
configuration and chain lives on a private tmpfs that disappears with the run, and the run
takes about two minutes.

```sh
tests/node/journey.sh
```

1. The verifier accepts the sealed revision-5 set produced by the setup interface.
2. A Normal Hot spend waits out its Hold while a Refresh is refused as subordinated, then is
   mined with a 3-of-5 witness and leaves `/pending`.
3. A mature Refresh consolidates the vault through the same quorum.
4. A Duress pair matches the Normal prefix across all five nodes' read routes and `/sign`
   before `T`, accounting for request-specific IDs, per-node alert histories and the heartbeat.
   Every node then locks down and refuses new requests. The standalone Escape stays while Bitcoin
   Core refuses it for its fee, by a `prioritisetransaction` delta, and is mined once that is gone.
5. In a second vault a below-floor Escape of about 16 000 vB reaches `btc-policy-operator escape-wallet serve` on
   loopback, which proves its credential after `T + delivery_horizon_secs`, builds the child
   and submits both in one `submitpackage`. The test checks the wallet's events, the parent's
   and the child's mempool entries and the package's confirmation. The child's own feerate is above
   Bitcoin Core's default `maxfeerate`. Beside it a vault with no escape operator sends a
   below-floor Escape that Bitcoin Core accepts by a delta.
6. In another vault a Hot-budget refusal under the Duress PIN still stages, arms and freezes
   a due Hot spend. Nothing leaves the vault, the guardian reports Lockdown, and a replacement
   guardian refuses the lost member’s configuration.

Each step prints one line, and the run ends with `journey: PASS` and exit 0.

The journey runs the loopback form. The routable form is exercised by two other runs.
`tests/regtest/multihost.sh` drives five nodes on five routable addresses through the same
operations, the route admission rules, a remote escape wallet inside the default export
window, the peer-delivery report across an unplugged signer, and a packet capture of every
link. [Multi-host regtest](regtest-federation.md#multi-host-regtest)
`tests/node/tls_checks.py` checks the certificate vectors against the test binary and against
its own reading of the profile. It then puts one signer behind a TLS listener, checks who each
route serves, and checks that the empty 401 is the same before and after an injected fault
poisons the signer.

## Conformance record

`tools/check_node_record.py` checks the record in the `node-record` gate stage. Every
requirement row cites runtime assertions and relevant executable exhibits or theorems. A pass
applies to the stated profile and the cited evidence. Partial rows give the remaining
scope. The checker validates registered runs, failure expressions, declared theorem names,
and the diagnostic each cited plant actually checks. Its controls cover broken or missing
citations, including commented-out assertions and unused diagnostic strings.

## Vault cache

The Escape needs the vault's confirmed coins at the chain tip. A background refresher keeps them
in a cache bound to one block, and the release driver only reads it (`WTC-5`). An Escape that is
due while the cache is behind the tip waits and is tried again. No release makes a scan call.

Every pass, ten seconds apart, takes the first source that serves (`WTC-6`):

1. **The node's own watch-only descriptor wallet.** It is blank, holds no private key and is not
   loaded when Core starts. Its name is a hash of the vault, the node id and the vault script. A
   read is one `listunspent`, one `listlockunspent` and one `listsinceblock` at the captured tip.
   Core hides a coin from its list once it knows an unconfirmed spend of it, even after that spend
   has left the mempool.
   While the wallet knows one, the read supplies nothing and the walk serves, so an Escape that Core
   evicted is sent again. The same holds while `listlockunspent` names a coin: Core leaves a coin
   that is locked with `lockunspent` out of the list too.
   Never edit this wallet. The node does not notice that `removeprunedfunds` took a transaction out
   of it, and can then count too small a vault (`WTC-8`).
2. **A walk of the new blocks**, at most 32 in one step, each linked to the one before it. When the
   chain replaced the top of what the cache holds, the walk first undoes those blocks, at most 100.
   It reads each by its hash and undoes it with its own data, last transaction first. The result is
   published only once its block is proved active, so a replaced block costs no scan.
3. **A full UTXO-set scan**, in a job of its own. The two sources above are tried again on every
   pass meanwhile. A finished scan is published at its own block while that block is on the
   active chain, however many blocks arrived since, and a walk brings it to the tip. A scan whose
   own block was replaced moves the cache through the same walk, but no wallet import starts from it.

**Long operations.** The scan, a wallet load and each range of a wallet import have no total time
limit (`WTC-4`). A quick poll every ten seconds asks Core how far the operation is. While it
advances, the node waits for as long as it takes. After ten minutes without progress the node
reports a stall and keeps waiting. It starts an operation again only when Core shows that it is no
longer running, with a pause that doubles from one second to a minute. Every other read keeps its
60 second deadline, and a failed one is tried again on a later pass.

**Large replies.** A block's reply repeats the script of every spent output, so a small transaction
can take it to many times the block's size. The node cuts those repeated scripts while it reads and
checks each transaction by its own bytes. What is left of a reply may take 32 MiB, and a scan's
reply 64 MiB.

**Shortages.** A guardian starts only once, so a passing shortage does not end it. A connection that
cannot be accepted costs that connection alone. A thread that cannot start is tried again for a
minute, and after that the process ends. Requests and `/healthz` can wait for that minute. The
Lockdown deadline does not.

**The wallet import** runs in the background and nothing waits for it (`WTC-7`, `WTC-8`). The node
registers `raw(<vault script>)` without a rescan, then rescans in ranges of at most 144 blocks and
records each finished range in a label inside the wallet. A restart or a lost connection resumes
after the last recorded range. The ranges go on until the last one ends at the block that is still
the tip: a block that arrives during the import can spend a coin the wallet does not know yet, and
Core sees that spend only in a rescan of the block. An inert `raw(OP_RETURN …)` marker that names
the settled block is imported last, so a wallet that has it is complete. A completed wallet that Core
has lost track of, for example after a deep reorganization, is imported again from a new scan, and
the cache waits for that scan.

`/healthz` reports both. `vault_wallet_serving` is `true` while the wallet serves the reads. It is
`false` while a coin is locked and while Core does not answer. An unconfirmed spend of a coin leaves
it as it is, although the walk then serves.
`vault_chain_sync` has three members (`API-19`): `state`, `percent` (a number while a scan reports
one, else `null`) and `automatic_escape_chain_ready`, which is `true` in state `ready` only.

| `state` | Meaning |
| --- | --- |
| `ready` | The cache is at the tip that the last check saw |
| `scanning` | A scan of this node is running, or waits for another scan on the same Core |
| `stalled` | The scan stopped advancing, or ended without a result and is about to start again |
| `catching_up` | There is a cache, it is behind the tip, and no scan runs |
| `never_synced` | There is no cache and no scan runs |

The guardian also writes a warning on standard error while Automatic Escape has no coins to work
with, and a line when it does. The report depends on the chain alone and never on a PIN or an
arm state.

With Core's wallet support off (`disablewallet=1`) the node serves from the scan and the walk, and
`vault_wallet_serving` stays `false`.

A watch pass covers at most 144 blocks and moves its place once all of them are proved. A long gap
is closed over several passes, one directly after the other, and a new block on top does not
discard one (`WTC-14`). A pass that reaches the tip it started with must end in that block, and one
that ends below it checks its last block after the tip, so a fork that was active only during the
scan raises no alert. Below the tip one gap remains: a fork that comes back between those two checks
passes both.

The watch starts 144 blocks below the tip that the node read when it started (`WTC-13`). It raises
no alert for a spend confirmed lower than that. It remembers the last 101 blocks it scanned. After a
reorganization it resumes above the newest of them that is still active, and says so on standard
error. When none is, it starts again at that first height, or 144 blocks below the tip if that is
lower.

`tests/node/chain_sync.sh` checks this against a real Bitcoin Core on a private regtest. A proxy
holds the scan's reply longer than the quick deadline, blocks arrive meanwhile and one connection
is dropped. Core then evicts the Escape, which is sent again. The block that mines it is replaced,
which costs no guardian a scan, with a wallet or without one. A second vault then has 20 000 other
transactions in the mempool and 20 more every second, and its Escape must leave within 15 seconds
of the deadline.

## The Escape's evidence

Before it signs, finalizes or hands off an Escape, the node reads what that decision needs from its
own Core and nothing else (`WTC-10`, `DUR-29`): the tip, every coin of the cache, every vault output
of a transaction it has authorized, the Escape's own inputs, and where the Escape and its unconfirmed
ancestors stand. It asks for each by name, twice, between two reads of the tip. The two answers must
be equal. One failure is tried again as a whole, and a second one ends that pass.

After slow work, such as Core's acceptance check or the escape operator's session, the node reads all
of it again and compares it with what it started from. Any difference ends the attempt. Core's fee
requirement is read each time and is not compared, so it may move or fail to be read. It matters only
to an export (`WTC-15`). At most 24 unconfirmed ancestors are accepted, each authorized and in the mempool
(`WTC-24`).

No such read asks for the whole mempool, so its size and its arrivals do not hold up an Escape. The
work does grow with the vault's coins and with the authorized transactions. The reads are samples: a
fact that changes and changes back between them is not seen.

## What the tests do not cover

- Timing, size, allocation and lock observables between Normal and Duress runs (F22) are
  outside the Lean theorem. `tests/regtest/f22.sh` measures wire bytes and latency, over
  TLS 1.3 between network namespaces by default and over loopback on request.
  [F22 empirical report](f22-empirical-report.md)
- The routable form was exercised between network namespaces and in five KVM guests on one
  physical host. The [VM drills](../deploy/pilot/README.md) include simulated delay and loss.
  Separate physical machines, public links between guardians and address translation are untested.
  Host names are resolved from a hosts file only: no name server is exercised, and a name
  whose resolution stalls delays that dial by the resolver's own timeouts.
- The certificate, read-credential, escape-operator, listen-address and peer-report encodings follow
  the specification's published vectors. No interoperation with another implementation is claimed.
- The node conformance evidence covers regtest. The pilot kit also supports public signet.
  Mainnet and real funds are outside the test profile.
- The journey runs every node against one Bitcoin Core. The five-backend federation adds the
  2-of-3 Recovery after its timelock and the crash, outage, partition and unavailable-signer
  faults. [Regtest federation](regtest-federation.md) The `s25-state` and lifecycle fixtures
  check injected poison on the same guard and server code.
- The busy mempool is one size and one rate on one machine. The Escape's reads grow with the vault's
  coins, and no test measures a vault with many.
- The node builds no retirement certificate, so nothing here shows that part of `WTC-10`.
- No test runs a scan or an import for hours. The scripted tests move a clock instead, and the
  live run shortens the limits. A wallet load whose connection is lost without a sign cannot be told
  from one that is still running until the wallet answers.
- Memory wiping is checked by scanning backed writable pages at sampled points. A clean scan
  does not exclude every transient copy.
- The PIN slot rules are checked on the test binary at test cost, on slots the test builds:
  both slot orders, a corrupt role mask and one Argon2id run for each slot on every ruling. No
  test shows that a guardian's slots are indistinguishable; that rests on the format and on the
  ceremony giving both slots the same parameters. The guess rates are one measurement on one
  processor. [PIN slots](#pin-slots)
- The memory scans check PINs in both programs during preparation and after accepted or refused
  preparation in the guardian. They check that both PIN slot verifiers are in locked pages. A guardian
  that has printed its bundle holds its signing and channel keys only in their locked mappings marked for exclusion from core dumps. The parent
  secret and the intermediate child key are absent from the sampled pages. Locked pages stay out of swap. Nothing here keeps them out of a hibernation image or a
  snapshot: the host must.
- Under the loopback form, loopback is the perimeter. A response on a native connection has five
  seconds.
- The node wipes the read credential when its serving loop returns. A process killed by a
  signal does not run that pass.
