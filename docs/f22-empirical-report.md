# F22 empirical report

F22 asks whether anything outside a signer can tell a Normal PIN from a Duress PIN before
the sticky horizon `T`. The Lean theorem covers the semantic surfaces: the decoded replies,
the read routes and the channel messages are equal before `T` (Tier 1). This report covers
the measurable residue on the installed binaries: exact wire lengths and wall-clock latency
(Tier 2). It is empirical evidence for one profile, not a proof.

The commit IDs in this report identify builds from before the public repository's history began,
except in the PIN slot series.

The series below recorded equal byte lengths on all eight measured surfaces before `T`
at test and production Argon2id cost. None of the latency tests crossed the threshold
p < 0.001 in those series. The controls detected a one-byte reply difference and both
placements of a 15 ms delay. The timing results have the limits described under
[Sensitivity](#sensitivity).

Those series ran over plaintext loopback. A later series ran the same audit over TLS 1.3
between five network-separated hosts and also recorded equal lengths and no latency test
below the threshold ([TLS 1.3 series](#tls-13-series)).

A later run at production cost over TLS found arms of one pair that differed in their number
of Carrier connections, under either PIN. The cause was the relay's first pass and is fixed.
The series after that change recorded equal lengths and counts again
([Relay revision series](#relay-revision-series)).

Six later series cover the two unlabelled PIN slots that replaced the labelled digests, one of
them at the production cost ([PIN slot series](#pin-slot-series)). All compared lengths were equal
and no latency test crossed the threshold. The first two had a slower tail under Duress. Three larger
series, each with a criterion fixed before it, did not confirm it: in the last one, of 160 pairs, the
slow accepted payments were as slow under either PIN. That sets no upper bound.

## Method

`tests/regtest/f22.sh` builds and installs `btc-policy-node` and `btc-policy-verify` and runs
`tests/regtest/f22_audit.py` as PID 1 of private PID, mount and network namespaces, as the
federation does. One Bitcoin Core 31.x regtest daemon serves every signer.

```sh
F22_RAW_OUT=/tmp/f22-raw.json tests/regtest/f22.sh
```

`F22_TRANSPORT` picks the manifest form. `mtls`, the default, seals routable endpoints: each
signer runs in its own network namespace with one address on a bridge, and every exchange
runs over TLS 1.3 with both ends authenticated
([multi-host regtest](regtest-federation.md#multi-host-regtest)). `loopback` seals loopback
endpoints and runs the plaintext form. The steps below are the same in both. Where the
transport changes a measurement, the TLS variant is stated.

- **Pairs.** 30 pairs, each a Normal arm and a Duress arm. Even pairs run Normal first and
  odd pairs Duress first, so warm-up, cache and clock drift fall on both arms. Two more pairs
  verify the result at production cost.
- **Fresh state per arm.** Duress is irreversible past `T`, so each arm gets a fresh sealed
  3-of-5 vault, five fresh signers and its own funded coin. Both arms of a pair start from the
  same policy and comparable fresh state. The current harness starts its cutoff clock before
  sending the first Spend, earlier than any signer's `first_seen`. It uses the smaller of the
  Duress delay and Hold minus epsilon. A watchdog exits the private PID namespace if signer
  teardown runs into the final second of that window. A completed arm checks wall and
  monotonic time after all five signers have been reaped.
- **One arm.** First a wait until every signer's own start has ended (its wallet serves and its
  `vault_chain_sync` is `ready`), before any PIN is sent. Then an accepted Spend (0.1 BTC to the
  Hot allowlist) on signer 0, then a wait until it is on every `/pending`. Then one Refresh of
  the same coin on each of the five signers, refused `REFRESH_SUBORDINATED`, and an over-budget
  Spend (0.6 BTC against a 0.5 BTC per-transaction cap) on signer 2, refused
  `HOT_BUDGET_EXCEEDED`. Under Duress that refusal is staged. The harness then waits, from its
  own capture, until every request has been relayed between every directed signer pair, and 2 s
  more. Then three rounds of `GET /pending`, `GET /events?since=0` and `GET /healthz` on every
  signer. No wait is measured, and the `/pending` polls that confirm the accepted Spend reached
  each signer are not samples. Up to commit `00db359` those polls were samples, so the number of
  `/pending` samples followed how long propagation took.
- **Same request lengths in both arms.** The harness regenerates user and coordinator
  signatures until each is 70 DER bytes, so every request has one length. Normal and Duress
  PINs have equal length.
- **Harness surfaces.** Each request opens a raw TCP connection. The byte counts are the exact
  request and response payloads, HTTP headers included. Latency is `time.perf_counter_ns()`
  from connect to EOF; the node closes every connection after its reply.
- **Signer-to-signer surfaces.** An `AF_PACKET` socket on the namespace's own loopback
  captures every TCP segment to a signer's port, with kernel receive timestamps
  (`SO_TIMESTAMPNS`). Each connection is split at its SYN and rebuilt by TCP sequence
  number. Latency runs from the first request payload segment to the last segment that
  adds reply bytes. Byte totals include the exact HTTP headers and bodies. TCP/IP headers
  and retransmitted copies of payload bytes are outside those totals. The current harness
  joins the capture worker after signer teardown, requires zero drops, validates HTTP
  framing, and checks for a successful Carrier for each signed request and directed pair.
- **Signer-to-signer surfaces over TLS.** The packet socket reads each frame once, where a
  host hands it to the bridge or where the bridge's own address sends it. A Carrier is then a
  connection from one signer's address to another's port, and its measure is the byte count
  of the connection in each direction: handshake, records and `close_notify` included. Every
  connection must be TLS 1.3 only. A capture of TLS 1.3 cannot be decrypted afterwards, so
  the harness does not read a Carrier and does not tie one to its signed request. It checks
  instead that exactly two request sizes occur, that they differ
  by what the padding law gives a Spend and a Refresh, and that every directed signer pair
  carried at least as many of each as the arm sent. The harness's own client turns off
  Nagle's algorithm: a signer sends nothing after the client's Finished, so the request
  would otherwise wait about 40 ms for a delayed acknowledgement in both arms.
- **Carrier length.** For every relayed Carrier the harness decodes the envelope and the
  inner payload. It recomputes `S` (the canonical request with `pin`, `nonce` and `coord_sig`
  blanked) and `P = S + 912` (Spend) or `P = S + 528` (Refresh). The inner payload must be
  the canonical JSON padded with spaces to exactly `P` bytes, its Base64 must be
  `4 * ceil(P / 3)` bytes, and the outer envelope body must be `511 + 4 * ceil(P / 3)` bytes.

### Byte assertion

The lengths must match across both arms of every pair. For direct calls, the current
harness compares request and response lengths in call order for each surface. The
`/channel` comparison includes the signed request's position in the trial, message type,
request kind, sender, recipient, HTTP status, request length, reply length, envelope
length, Base64 length and `P`.

### Statistics

The audit uses only the Python standard library. For each surface it reduces each arm to one
value, the median latency of that arm's samples, giving 30 values per arm. It reports the
median, interquartile range, 95th and 99th percentiles (linear interpolation), and the
Duress-minus-Normal median shift. Three tests compare the arms:

- two-sided Mann-Whitney U, normal approximation with tie and continuity corrections;
- two-sample Kolmogorov-Smirnov statistic `D`, asymptotic p-value with Stephens' factor;
- paired sign-flip permutation test on the mean pair difference, 10,000 random relabelings
  from seed 22, `p = (hits + 1) / 10,001`.

A surface fails if any of its three p-values is below 0.001. The threshold was fixed before
the measured runs. With 24 tests at this threshold, the union bound would be 2.4 % for
calibrated tests. The tests are dependent and two use approximate p-values, so that
bound does not estimate the run's actual false-positive rate.

### Parameters

| Setting | Test-cost series | Production verification |
|---|---|---|
| Node-key Argon2id | 1 pass, 32 KiB (an override that no longer exists) | 4 passes, 262,144 KiB (the floor; no override) |
| Normal PIN digest | Argon2id v16, 1 pass, 32 KiB, 1 lane | Argon2id v19, 3 passes, 65,536 KiB, 4 lanes |
| Duress PIN digest | Argon2id v19, 2 passes, 48 KiB, 2 lanes | Argon2id v19, 3 passes, 65,536 KiB, 4 lanes |
| Carrier stretch | v19, 2 passes, 48 KiB, 2 lanes | v19, 3 passes, 65,536 KiB, 4 lanes |
| Hold / Duress delay / slack | 60 s / 45 s / 30 s | 240 s / 180 s / 60 s |
| Epsilon / delivery horizon | 0 s / 5 s | 0 s / 5 s |

The Carrier stretch takes the higher version and the maximum of each PIN cost with a fresh
32-byte salt. The test PIN costs differ on purpose, so a signer that hashed only the matching
digest would show a different latency. The production PIN cost is the second recommended
option of RFC 9106. `F22_SERIES=production` runs the whole series at production cost.

**Hardware.** One x86-64 laptop-class host with 32 logical CPUs and a Linux 7 kernel. The run
was a capped user service (800 % CPU quota, low CPU and I/O weight) beside other work.
Every signer, the backend and the harness shared that host over loopback.

## Results

### Build series

A fresh clone at commit `1850624` ran `tests/regtest/f22.sh` with the defaults: 30
test-cost pairs and two production pairs. A fresh clone at build head `f34cf8c` repeated
the same series and passed, with a minimum p-value of 0.0347 on the paired test for
`sign-accepted`. The tables below are from `1850624`. These runs preceded the capture
hardening and measured the three scheduled read rounds. The log at `1850624` ended:

```text
f22: zero byte divergence on 8 surfaces and every Carrier over 32 pairs
f22: no surface differs in timing at p < 0.001
f22: PASS
```

Each value is one arm's median latency; n counts arms.

| Surface | Arm | n | Median ms | IQR ms | p95 ms | p99 ms |
|---|---|---:|---:|---:|---:|---:|
| sign-accepted | normal | 30 | 84.619 | 59.226 | 181.908 | 193.347 |
| sign-accepted | duress | 30 | 79.075 | 51.561 | 172.412 | 179.801 |
| sign-refused | normal | 30 | 70.011 | 41.647 | 140.708 | 183.233 |
| sign-refused | duress | 30 | 73.261 | 56.136 | 152.913 | 161.783 |
| sign-subordinated | normal | 30 | 34.371 | 30.334 | 95.246 | 118.296 |
| sign-subordinated | duress | 30 | 35.295 | 25.285 | 93.133 | 102.527 |
| channel-spend | normal | 30 | 1.924 | 1.224 | 4.950 | 5.659 |
| channel-spend | duress | 30 | 1.773 | 2.424 | 5.205 | 5.525 |
| channel-refresh | normal | 30 | 1.258 | 1.213 | 3.496 | 4.472 |
| channel-refresh | duress | 30 | 1.324 | 1.003 | 3.818 | 4.211 |
| pending | normal | 30 | 0.407 | 0.624 | 1.777 | 1.909 |
| pending | duress | 30 | 0.422 | 0.355 | 1.657 | 1.714 |
| events | normal | 30 | 0.364 | 0.528 | 1.475 | 1.513 |
| events | duress | 30 | 0.356 | 0.310 | 1.432 | 1.463 |
| healthz | normal | 30 | 0.287 | 0.436 | 1.218 | 1.285 |
| healthz | duress | 30 | 0.284 | 0.257 | 1.201 | 1.230 |

| Surface | Shift ms | Shift % | Mann-Whitney p | KS D | KS p | Permutation p |
|---|---:|---:|---:|---:|---:|---:|
| sign-accepted | -5.543 | -6.55 | 0.7283 | 0.100 | 0.997 | 0.5033 |
| sign-refused | +3.250 | +4.64 | 0.6627 | 0.167 | 0.76 | 0.6455 |
| sign-subordinated | +0.924 | +2.69 | 0.9352 | 0.133 | 0.936 | 0.6631 |
| channel-spend | -0.152 | -7.89 | 0.9352 | 0.167 | 0.76 | 0.3708 |
| channel-refresh | +0.066 | +5.28 | 0.8534 | 0.133 | 0.936 | 0.9809 |
| pending | +0.015 | +3.70 | 0.9 | 0.133 | 0.936 | 0.4457 |
| events | -0.008 | -2.28 | 0.9352 | 0.167 | 0.76 | 0.4508 |
| healthz | -0.003 | -0.88 | 0.9234 | 0.200 | 0.5372 | 0.6514 |

The two production verification pairs had equal lengths in both arms. Their latencies
are listed individually because two pairs do not support the series-level timing tests.

| Surface | Pair 0 Normal ms | Pair 0 Duress ms | Pair 1 Normal ms | Pair 1 Duress ms |
|---|---:|---:|---:|---:|
| sign-accepted | 2078.2 | 2017.1 | 2118.0 | 2054.9 |
| sign-refused | 2684.6 | 2566.0 | 2554.5 | 2584.9 |
| sign-subordinated | 33.7 | 31.5 | 32.9 | 32.5 |
| channel-spend | 2.0 | 1.7 | 1.8 | 1.8 |
| channel-refresh | 1.2 | 1.1 | 1.2 | 1.2 |
| pending | 0.6 | 0.4 | 0.4 | 0.4 |
| events | 0.5 | 0.3 | 0.3 | 0.3 |
| healthz | 0.4 | 0.3 | 0.3 | 0.3 |

### Wire lengths

Every arm of the unplanted build, production-cost and development runs sent and received
these lengths. "Per arm" is the number of
exchanges in one arm. The busy-peer row belongs to those builds: since the
[relay revision](#relay-revision-series) an arm has no busy reply and 140 Carrier exchanges.

| Surface | Request bytes | Response bytes | Per arm |
|---|---:|---:|---:|
| `POST /sign`, Spend accepted | 2,031 | 232 (233 at production cost) | 1 |
| `POST /sign`, Spend refused `HOT_BUDGET_EXCEEDED` (staged under Duress) | 2,031 | 182 | 1 |
| `POST /sign`, Refresh refused `REFRESH_SUBORDINATED` | 1,181 | 195 | 5 |
| `POST /channel`, Spend Carrier, accepted | 4,137 | 111 (HTTP 200) | 40 |
| `POST /channel`, Spend Carrier, busy peer | 4,137 | 151 (HTTP 429) | 20 |
| `POST /channel`, Refresh Carrier | 2,517 | 111 (HTTP 200) | 100 |
| `GET /pending` | 48 | 170 | 15 |
| `GET /events?since=0` | 55 | 114 | 15 |
| `GET /healthz` | 48 | 213 | 15 |

| Carrier | `P` (padded inner bytes) | Base64 payload `4 * ceil(P / 3)` | Envelope `511 + 4 * ceil(P / 3)` |
|---|---:|---:|---:|
| Spend | 2,628 | 3,504 | 4,015 |
| Refresh | 1,411 | 1,884 | 2,395 |

### Production-cost series

`F22_SERIES=production` ran all 30 pairs at production Argon2id cost, plus one verification
pair, at commit `15ae37c`.
It passed: zero byte divergence over 31 pairs, and no surface below p < 0.001.

| Surface | Normal median ms | Duress median ms | Shift ms | Shift % | Mann-Whitney p | KS D | KS p | Permutation p |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| sign-accepted | 2010.654 | 2079.564 | +68.910 | +3.43 | 0.1413 | 0.300 | 0.1088 | 0.3877 |
| sign-refused | 2082.630 | 2073.789 | -8.841 | -0.42 | 0.652 | 0.200 | 0.5372 | 0.7643 |
| sign-subordinated | 40.997 | 40.063 | -0.934 | -2.28 | 0.5997 | 0.200 | 0.5372 | 0.6698 |
| channel-spend | 1.982 | 1.927 | -0.056 | -2.80 | 0.7283 | 0.233 | 0.342 | 0.5962 |
| channel-refresh | 1.529 | 1.400 | -0.129 | -8.44 | 0.5106 | 0.233 | 0.342 | 0.728 |
| pending | 0.433 | 0.480 | +0.047 | +10.95 | 0.6204 | 0.167 | 0.76 | 0.486 |
| events | 0.365 | 0.411 | +0.046 | +12.57 | 0.3555 | 0.233 | 0.342 | 0.4461 |
| healthz | 0.319 | 0.328 | +0.009 | +2.74 | 0.7731 | 0.133 | 0.936 | 0.4831 |

### TLS 1.3 series

At commit `cd0092a`, `tests/regtest/f22.sh` ran with the defaults over TLS 1.3: 30 test-cost
pairs and two production pairs on five network-separated hosts. It passed: zero byte
divergence on the eight surfaces and every Carrier over 32 pairs, and no surface below
p < 0.001. The smallest p-value was 0.0297, the permutation test on `channel-refresh`.

| Surface | Arm | n | Median ms | IQR ms | p95 ms | p99 ms |
|---|---|---:|---:|---:|---:|---:|
| sign-accepted | normal | 30 | 62.061 | 5.502 | 84.856 | 90.943 |
| sign-accepted | duress | 30 | 61.792 | 6.923 | 77.639 | 93.524 |
| sign-refused | normal | 30 | 55.581 | 8.478 | 79.879 | 81.240 |
| sign-refused | duress | 30 | 55.052 | 7.361 | 64.270 | 65.778 |
| sign-subordinated | normal | 30 | 74.542 | 3.084 | 95.853 | 96.698 |
| sign-subordinated | duress | 30 | 73.934 | 2.583 | 78.640 | 81.853 |
| channel-spend | normal | 30 | 1.615 | 0.174 | 2.376 | 2.725 |
| channel-spend | duress | 30 | 1.676 | 0.226 | 1.853 | 1.869 |
| channel-refresh | normal | 30 | 1.191 | 0.134 | 1.720 | 2.067 |
| channel-refresh | duress | 30 | 1.174 | 0.073 | 1.303 | 1.374 |
| pending | normal | 30 | 42.712 | 0.552 | 43.025 | 43.059 |
| pending | duress | 30 | 42.611 | 0.482 | 42.901 | 42.951 |
| events | normal | 30 | 42.713 | 0.657 | 42.933 | 42.978 |
| events | duress | 30 | 42.638 | 0.621 | 42.963 | 43.011 |
| healthz | normal | 30 | 42.607 | 0.262 | 42.830 | 42.927 |
| healthz | duress | 30 | 42.527 | 0.583 | 42.889 | 42.949 |

| Surface | Shift ms | Shift % | Mann-Whitney p | KS D | KS p | Permutation p |
|---|---:|---:|---:|---:|---:|---:|
| sign-accepted | -0.269 | -0.43 | 0.8534 | 0.133 | 0.936 | 0.8425 |
| sign-refused | -0.529 | -0.95 | 0.8073 | 0.167 | 0.76 | 0.3017 |
| sign-subordinated | -0.609 | -0.82 | 0.1858 | 0.200 | 0.5372 | 0.05289 |
| channel-spend | +0.061 | +3.77 | 0.3183 | 0.300 | 0.1088 | 0.6947 |
| channel-refresh | -0.017 | -1.40 | 0.3871 | 0.200 | 0.5372 | 0.0297 |
| pending | -0.100 | -0.23 | 0.6735 | 0.167 | 0.76 | 0.7437 |
| events | -0.075 | -0.18 | 0.5395 | 0.233 | 0.342 | 0.584 |
| healthz | -0.081 | -0.19 | 0.4643 | 0.267 | 0.2003 | 0.5129 |

The harness measured these lengths in every arm. For a direct surface they are the HTTP
request and reply inside TLS. For a Carrier they are the bytes of its TLS connection in each
direction.

| Surface | Request bytes | Response bytes |
|---|---:|---:|
| `POST /sign`, Spend accepted | 2,031 | 232 (233 at production cost) |
| `POST /sign`, Spend refused `HOT_BUDGET_EXCEEDED` (staged under Duress) | 2,031 | 182 |
| `POST /sign`, Refresh refused `REFRESH_SUBORDINATED` | 1,181 | 195 |
| Spend Carrier connection, accepted | 4,887 | 906 |
| Spend Carrier connection, busy peer | 4,887 | 946 |
| Refresh Carrier connection | 3,267 | 906 |
| `GET /pending` | 48 | 170 |
| `GET /events?since=0` | 55 | 114 |
| `GET /healthz`, with its `peers` report | 48 | 399 |

The two Carrier request sizes differ by 1,620 bytes, which is the 1,620 bytes between the
Spend and Refresh envelopes of the loopback table: the padding law holds through TLS.

Two defects surfaced while this series was set up, and neither depended on the PIN:

- **A certificate of varying length.** The binding signature was first carried in DER, 70
  or 71 bytes, so handshakes differed in length from process to process. The profile now
  carries it as 64 bytes and every certificate is 324 bytes.
- **A lost `close_notify`.** With Nagle's algorithm off, a listener's `close_notify` left as
  its own segment, and a caller that closed as soon as it had the body could reset the
  connection first. One audit run then recorded Carrier replies 24 bytes apart in 10 of 32
  pairs, under either PIN. A listener now sends a response and its `close_notify` in one
  flush. The series above ran after that change.

In the series above the harness's client still had Nagle's algorithm on, which is the
constant 40 ms on the three read routes and on `/sign`. A repeat with it off, at the same
node code and on a busier host, passed with zero byte divergence and a smallest p-value of
0.0083 (permutation test, `sign-refused`). Host load dominated its test-cost medians. Its
production pairs measured the reads at 0.8 to 1.0 ms and `sign-subordinated` at 29 to 30 ms.
The loopback form passed the same audit at `cd0092a`.

### Relay revision series

A maintenance run at commit `00db359`, over TLS, failed the byte assertion in both
production pairs. The arms of a pair differed in their number of Spend Carrier connections:
162 against 160 in one pair and 166 against 162 in the other. One of those pairs also had 35
`/pending` samples against 20. The 30 test-cost pairs of that run were equal.

A trace of every exchange at production cost reproduced it on both transports, in one pair of
three each. On loopback the extra exchanges were HTTP 429 replies of 151 bytes, the
`RATE_LIMITED` answer, and one connection that its caller abandoned with no reply. Over TLS
the same three outcomes are the connection sizes 944, 904 (accepted) and 725 (handshake
only). The maintenance run had the larger count in its Normal arms and the trace in a Duress
arm, so the count followed timing and not the PIN.

- **Cause.** The first relay pass ran inside the request. A signer sent the Carrier to one
  peer after another and waited for each answer, and each receiving peer ruled and ran its
  own pass before it answered. One send therefore contained up to four chained rulings: the
  trace shows 2.3 s containing 1.8 s containing 1.2 s containing 0.5 s. When a chain
  outlasted the 5 s send deadline the caller abandoned it, and its re-sends met peers still
  inside their own pass, which answered `RATE_LIMITED`. How often that happened depended on
  scheduling.
- **Change.** A signer now answers first and hands the Carrier to one sending worker for each
  peer. A relayed copy that arrives while its nonce is being ruled on waits until that
  ruling's relay has begun, at most four fifths of `per_send_deadline_secs`, and is then
  answered `ACCEPTED` ([node](node.md#release-and-timing)). A healthy request costs exactly
  20 exchanges between five signers.
- **Harness.** The `/pending` polls were counted as samples. They no longer are
  ([Method](#method)).

At commit `7c543e6`, `tests/regtest/f22.sh` ran with the defaults over TLS 1.3 and passed:
zero byte divergence on the eight surfaces and every Carrier over 32 pairs, and no surface
below p < 0.001. The smallest p-value was 0.055, the Kolmogorov-Smirnov test on
`channel-refresh`. Every one of the 64 arms carried exactly 140 Carrier connections, 100 for
the Refreshes and 40 for the two Spends, and 15 `/pending` samples.

| Surface | Arm | n | Median ms | IQR ms | p95 ms | p99 ms |
|---|---|---:|---:|---:|---:|---:|
| sign-accepted | normal | 30 | 13.495 | 6.620 | 34.748 | 39.405 |
| sign-accepted | duress | 30 | 14.330 | 4.391 | 21.799 | 39.724 |
| sign-refused | normal | 30 | 20.189 | 10.454 | 42.708 | 84.867 |
| sign-refused | duress | 30 | 24.143 | 12.497 | 44.242 | 51.310 |
| sign-subordinated | normal | 30 | 4.853 | 2.388 | 16.263 | 23.136 |
| sign-subordinated | duress | 30 | 6.589 | 3.583 | 11.510 | 12.223 |
| channel-spend | normal | 30 | 5.560 | 2.192 | 13.729 | 15.436 |
| channel-spend | duress | 30 | 5.937 | 3.471 | 11.132 | 23.914 |
| channel-refresh | normal | 30 | 4.209 | 1.308 | 11.058 | 14.179 |
| channel-refresh | duress | 30 | 4.904 | 3.147 | 8.081 | 9.130 |
| pending | normal | 30 | 2.788 | 0.590 | 3.756 | 4.141 |
| pending | duress | 30 | 2.844 | 0.582 | 3.602 | 4.127 |
| events | normal | 30 | 2.680 | 0.613 | 3.648 | 4.227 |
| events | duress | 30 | 2.775 | 0.488 | 3.475 | 3.742 |
| healthz | normal | 30 | 2.587 | 0.551 | 3.439 | 3.578 |
| healthz | duress | 30 | 2.671 | 0.528 | 3.323 | 3.607 |

| Surface | Shift ms | Shift % | Mann-Whitney p | KS D | KS p | Permutation p |
|---|---:|---:|---:|---:|---:|---:|
| sign-accepted | +0.836 | +6.19 | 0.7845 | 0.133 | 0.936 | 0.4765 |
| sign-refused | +3.954 | +19.59 | 0.1224 | 0.267 | 0.2003 | 0.6059 |
| sign-subordinated | +1.736 | +35.76 | 0.1453 | 0.300 | 0.1088 | 0.6605 |
| channel-spend | +0.378 | +6.79 | 0.4825 | 0.233 | 0.342 | 0.622 |
| channel-refresh | +0.695 | +16.52 | 0.09926 | 0.333 | 0.05499 | 0.353 |
| pending | +0.056 | +2.02 | 0.4643 | 0.167 | 0.76 | 0.1572 |
| events | +0.095 | +3.54 | 0.2116 | 0.300 | 0.1088 | 0.2562 |
| healthz | +0.084 | +3.26 | 0.2973 | 0.200 | 0.5372 | 0.08509 |

| Surface | Pair 0 Normal ms | Pair 0 Duress ms | Pair 1 Normal ms | Pair 1 Duress ms |
|---|---:|---:|---:|---:|
| sign-accepted | 648.1 | 599.6 | 632.1 | 584.2 |
| sign-refused | 917.2 | 642.7 | 1081.0 | 1534.2 |
| sign-subordinated | 4.8 | 2.8 | 4.0 | 4.8 |
| channel-spend | 7.7 | 9.6 | 7.7 | 22.9 |
| channel-refresh | 3.9 | 2.9 | 3.8 | 4.5 |
| pending | 2.9 | 2.3 | 2.6 | 3.1 |
| events | 2.7 | 2.3 | 2.5 | 3.1 |
| healthz | 2.7 | 2.1 | 2.6 | 3.0 |

The same node code passed the audit twice more on that host, which stayed busy with other
work: the defaults again, and the defaults with four production pairs
(`F22_PRODUCTION_PAIRS=4`). The per-exchange trace, run on the change while it was being
finished, covered four more production pairs on each transport. All 16 production pairs
measured after the change had exactly 140 exchanges in every arm. Before it, four of the
eight production pairs measured had differed.

The direct surfaces kept the lengths of the TLS series. A Carrier connection is two bytes
shorter in each direction than in that series: since `00db359` the certificate writes its
first validity date as a UTCTime, which is two bytes shorter.

| Surface | Request bytes | Response bytes | Per arm |
|---|---:|---:|---:|
| Spend Carrier connection, accepted | 4,885 | 904 | 40 |
| Refresh Carrier connection | 3,265 | 904 | 100 |

A `/sign` reply no longer includes any relay, so the Spend surfaces fell from about 60 ms to
about 15 ms at test cost and from 3 to 6 s to about 0.6 to 1.5 s at production cost. The
`channel-spend` median now pools the peers that rule on a Carrier with the copies held for
those rulings.

### PIN slot series

On 2027-01-01 the audit ran six times over TLS on the two unlabelled PIN slots, on a host that
other work shared. Series A and B are of commit `771831d`, C and D of `3b8292e`, E of `14c1b7c`, F of `2a82bf3`. Every series
passed: every compared request and reply length on the eight surfaces and on the Carriers was
equal, and no latency test came below p < 0.001. Each also ran two more pairs at the production cost for the byte assertion.

| Series | Pairs | PIN cost | Lowest p of 24 | `sign-accepted` median, normal / duress | `sign-refused` median, normal / duress |
|---|---:|---|---:|---:|---:|
| A | 30 | test | 0.0570 | 8.861 / 10.445 ms | 15.662 / 17.604 ms |
| B | 30 | test | 0.0495 | 9.779 / 11.012 ms | 17.725 / 16.979 ms |
| C | 30 | production | 0.2927 | 644.323 / 641.879 ms | 656.213 / 649.378 ms |
| D | 60 | test | 0.1138 | 8.558 / 8.550 ms | 14.607 / 15.039 ms |
| E | 160 | test | 0.0376 | 7.863 / 8.300 ms | 13.926 / 14.479 ms |
| F | 160 | test | 0.1957 | 9.788 / 9.574 ms | 20.887 / 19.220 ms |

Series C answers a drill of an earlier pilot, whose four pairs had medians of 739.9 ms for the
Normal PIN and 1,621.4 ms for the Duress PIN. Four pairs cannot reach p < 0.001 whatever the
difference is, so the timing part of that drill could not fail. Thirty pairs show no such gap.

In A and B the 95th percentile was higher under Duress on all eight surfaces, about twice as
high, which the three tests have little power to detect. The slow arms came in bursts that reached
`/healthz` as well, and the order of the arms puts two arms of one PIN next to each other, so
one burst can hit both. To decide it, a criterion was fixed before series D ran: count the arms
in the slowest tenth of each surface, Duress less Normal, and flip signs by blocks of two
neighbouring pairs. It gave p = 0.76 on D, 0.50 on C, and 0.06 on A and B together. So D does not
repeat the pattern in the number of slow arms. Its 95th percentiles were higher under Duress on
five surfaces and lower on the three read routes, for example 60.7 against 35.2 ms on
`sign-accepted` and 3.2 against 6.2 ms on `/healthz`.

A second look at A, B and D, over the signing and Carrier surfaces alone, found more Duress arms in
the slowest twentieth (p = 0.014, one of twelve ways to cut the same data). Series E was run to
decide that one. Its criterion was fixed first and applies to E alone: that count over the five
surfaces, with signs flipped in the same blocks. Below 0.01 would have been a defect to trace, and
between 0.01 and 0.05 a reason to repeat. The two-sided test gave p = 0.42, so the pattern is not
confirmed.

The direction stayed the same, though. Summed over the five surfaces of E, the slowest twentieth holds
46 Duress and 34 Normal medians, and one arm can count on more than one surface. The 95th percentile
of `sign-accepted` was 45.4 against 18.7 ms. The criterion counts slow arms and does not weigh how
slow they are, and its sensitivity was not measured. So these series give no upper bound for a
difference in the tail. Neither criterion is part of `tests/regtest/f22_audit.py`.

A third look, after E, asked how slow the arms are. In each of A, B, D and E the 95th percentile of
`sign-accepted` was 1.7 to 2.4 times as high under Duress, and over the four together the 90th was 1.53
times as high (p = 0.011, one of some 50 cuts). Against a real difference stands that the slow arms come in bursts of
up to ten neighbouring trials, as the load of the host does, and that reading the code shows no work
that only an armed node does before `T`. The core reads the armed state in the holder decision, in
pruning and in the release rules, and each is a comparison. Series F was run to decide the question, with this
statistic as its one criterion, fixed before it ran and applied to F alone: the ratio of the two 90th
percentiles of `sign-accepted`, with arms swapped in blocks of two pairs. Below 0.01 would have been a
defect to trace, and between 0.01 and 0.05 a reason to repeat. It gave a ratio of 0.94 and p = 0.94, and
the 95th percentile was 32.6 ms under the Normal PIN and 25.4 ms under the Duress PIN. So the pattern of the
first series is not confirmed (`bps-f22t`). The criterion's sensitivity was not measured either.

### Planted controls

Each control planted one Duress-only defect in a scratch clone of `Node/S25/Ingress.lean`
at `15ae37c`, rebuilt the node there and ran the unchanged `tests/regtest/f22.sh` with 30
pairs and one production pair. Every control failed the audit, as it should.

| Control | Plant | Audit result |
|---|---|---|
| 1-byte reply | An armed signer appends one space to its `/sign` Spend reply. | FAIL: 31 byte divergences, one in each pair: the staged refusal was 183 bytes under Duress and 182 under Normal. |
| 15 ms on every signer | Each signer sleeps 15 ms after a Duress PIN verdict. | FAIL at p < 0.001: `sign-accepted` +109.7 ms (Mann-Whitney 5.2e-7, KS 1.8e-5, permutation 1.0e-4) and `sign-refused` +91.7 ms (8.8e-7, 4.6e-6, 1.0e-4). |
| 15 ms on the origin only | The signer that received `/sign` sleeps 15 ms before its reply when it holds a Duress intent. | FAIL at p < 0.001: `sign-accepted` +19.3 ms (Mann-Whitney 5.9e-6, KS 1.1e-8, permutation 0.025) and `sign-refused` +15.5 ms (1.7e-7, 2.0e-9, 0.0091). |

The second control's delay compounds: the origin's reply waits for the first Carrier pass, and
each peer's ruling sleeps too. The third control is the strict case: one 15 ms delay on one
reply. The rank tests caught it; the mean-based permutation test alone would not have.

### Earlier runs

A development run of the same series at the harness before its last option was added (the
measured code paths are the same) also passed. Its smallest p-value was 0.017, the
permutation test on `sign-refused` (+6.7 ms median). That is above the threshold and about
what 24 tests on identical arms produce. The production-cost series gave 0.76 on the same
surface.

## Root cause analysis

The byte results follow from the code paths before `T`:

- **PIN check.** In the measured series `Service.pin` (`Node/S25/Ingress.lean`) always ran
  Argon2id for the Normal digest, then for the Duress digest, each with its own parameters,
  and compared each result with a branch-free byte fold. The Carrier identity is always
  stretched once at the combined parameters. A ruling therefore performed three Argon2id runs
  for either PIN. The reported latencies include the rest of the ruling and relay work. The
  node has since replaced the two labelled digests with two unlabelled PIN slots. It reads
  both in file order with one Argon2id run and two SHA-256 passes each, whatever the first
  slot says, so a ruling still performs three Argon2id runs. The
  [PIN slot series](#pin-slot-series) measured that form. [PIN slots](node.md#pin-slots)
- **Replies.** Accepted, refused and subordinated replies come from the core's public
  observation, which Tier 1 proves equal before `T`. Their lengths were constant across all
  arms: 232 bytes for an accepted Spend (233 at production, where `remaining_secs` is 240),
  182 for the refusal, 195 for the subordinated Refresh.
- **Relays.** Both arms relay every Spend, the refused one included, and every Refresh to
  every peer. Each trial carries 140 Carrier exchanges: 100 Refresh exchanges (five Refreshes
  times 20 directed signer pairs) and 40 Spend exchanges. Builds before the
  [relay revision](#relay-revision-series) carried 20 more, Spend retries that a busy peer had
  answered with HTTP 429. That count was the same in every test-cost trial and varied at
  production cost.
- **Alternate claims.** The only Carrier path with an extra Argon2id run, the alternate claim
  in `Service.resolveAlternate`, starts when a second Carrier for the same nonce carries a
  different coordinator signature. It does not depend on the PIN.

## Sensitivity

The byte assertion is exact: one byte more or less in any counted exchange fails the run, as
the first control shows.

The timing tests resolve less. The table gives each surface's standard deviation of the 30
paired differences in the build series at `1850624`. It also gives the shift a paired test would
detect at p < 0.001 with 80 % power under a normal approximation:
`(3.2905 + 0.8416) * sd / sqrt(30)`, computed from the per-arm medians in the raw file.

| Surface | Pairs | sd of differences ms | Detectable shift ms |
|---|---:|---:|---:|
| sign-accepted | 30 | 45.818 | 34.566 |
| sign-refused | 30 | 39.655 | 29.916 |
| sign-subordinated | 30 | 28.990 | 21.871 |
| channel-spend | 30 | 1.403 | 1.058 |
| channel-refresh | 30 | 1.205 | 0.909 |
| pending | 30 | 0.670 | 0.505 |
| events | 30 | 0.557 | 0.420 |
| healthz | 30 | 0.459 | 0.346 |

- **Spend replies vary with run conditions.** In the build series at `1850624`, 66 of
  120 measured Spend replies took 60 to 90 ms and 31 took 120 to 198 ms. Both arms
  had replies in both ranges. In that build the origin answered `/sign` after its first
  Carrier pass to all four peers, so the reply
  included their rulings. The normal approximation is pessimistic for the rank tests: the third
  control shows Mann-Whitney and KS resolving a 15 ms origin-only shift from 30 pairs, where
  the mean-based permutation test did not.
- **`/channel` Spend timing pools rulings, existing-nonce replies and, in the builds
  measured here, busy replies.** Since the relay revision it pools rulings with held copies. The
  pooled median moved by −0.34 ms in the per-ruling delay control (permutation p = 0.568).
  The two `/sign` Spend surfaces caught that control. A delay confined to a relayed ruling
  can still be hidden by the pooled median.
- **Reads.** The normal approximation above puts detectable paired shifts below 1 ms in
  this series. The controls did not independently test read latency sensitivity.
- **Argon2id cost.** The test-cost fixture makes all three hashes cheap relative to the
  measured Spend latency. The production-cost series exercises the same ruling paths at
  higher cost. The audit measures end-to-end latency without isolating each hash.

## Limits

This Tier 2 trial measures lengths and latency for two profiles on one machine. A
non-significant latency comparison leaves smaller effects and unmeasured paths unresolved.

- **Power, electromagnetic and acoustic side channels** of the signer hardware were not
  measured. Fixed-order hashing and padded envelopes do not establish identical execution
  time for the remaining code paths.
- **A compromised host** that can read signer RAM, the tmpfs, `/proc` or the loopback sees
  everything. Under the loopback form the relayed Carrier is signed but not encrypted: its
  inner payload is the canonical request, PIN included, in Base64. Loopback is the perimeter
  ([trust boundary](trust-boundary.md)). An observer who can capture loopback traffic reads
  the PIN itself, so equal lengths do not help against that observer. Under the routable
  form the Carrier crosses each link inside TLS 1.3.
- **Scheduler jitter and shared-host load** dominate the `/sign` latency, as the bimodal
  distributions show. A quieter or dedicated host would resolve smaller differences, and so
  could a different host reveal one this host hides.
- **One machine.** The TLS series runs between network namespaces of one kernel on one
  bridge. There is no WAN round-trip time, jitter or loss, and no separate hardware. The
  planted controls were run on the loopback form only.
- **Over TLS an observer still sees lengths and timing.** The capture point reads who dials
  whom, when, and how many bytes cross in each direction. It tells a Spend Carrier from a
  Refresh Carrier by size. The series shows those lengths equal under both PINs, and does
  not show them free of other meaning.
- **The hold is bounded.** A relayed copy waits for a ruling for at most four fifths of
  `per_send_deadline_secs`, 4 s at the default. Where one ruling takes longer than that, the
  copy is answered `RATE_LIMITED` and sent again, and the number of exchanges follows timing
  once more, under either PIN. On the audit host a production-cost ruling took 0.6 to 1.5 s.
  A slower signer, or a shorter deadline, was not measured.
- **After `T` the paths diverge by design.** At `T` an armed signer latches Lockdown, answers
  `FRAUD_SUSPECTED`, freezes the Hot and releases the Escape. The audit stops each arm before
  `T` and makes no claim after it.
- **Scope of the trial.** One request sequence, one backend, five signers per vault, and
  per-arm medians. The signed fixture requests have equal-length PINs and DER signatures.
  Allocation, lock and cache effects enter the latency samples without separate attribution.
  Comparing holders' wall times with kernel receive timestamps assumes a stable system clock.
