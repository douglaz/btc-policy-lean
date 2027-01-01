# Public signet run, 2026-12-26 to 2026-12-28

This is the second public signet run of the pilot, with two Rust guardians and three Lean guardians,
on two sets of builds. Set A passed drills 1 to 8 and 10 and failed drill 11: the bytes between guardians
differed in two of its four pairs ([section 4](#4-findings)). Set B passed drills 1, 11 and 9. The one-day
soak on set B passed its 25 hourly checkpoints with no alert.

A review of the source after the drills reproduced three open P1 defects in the policy core of the Rust
guardian. The core is the same file in both sets. The run did not exercise them. [Section 4](#4-findings)
describes them. The Rust guardian must not hold real funds.

Two changes were published between the sets: the Rust guardian got its own descriptor wallet, and the Lean guardian's wallet import
was repaired. Set B has both changes.
This report follows the [pilot report template](pilot-signet-report.md). The first run is in
[its own report](pilot-signet-2026-12-23.md).

## 1. Run

| Field | Set A | Set B |
| --- | --- | --- |
| Commit, Lean | `d177628d6e14770e8b35e250d104b79c7a17ef69` | `065ff4adc9d0ca9e0e0e707ddc0c379df4063fd3` |
| Commit, Rust | `6206dd1615093987014309531aaa16a032b9f7db` | `85b904180c2f636be8dfe6189cfea28e3eb502ee` |
| `btc-policy-node` SHA-256 | `fcfad743295d0ba9af1aa0e3173edc6c2ff3ae2a8754e6ba0d7a59bc9bd2b5a0` | `6d8f207b9b387e216d0043ab44ccfa0bab050c39ab271352aad375700b6f9cc7` |
| `btc-policy-node-rs` SHA-256 | `094135cef21319f191fafd6af718d6fbca24e93b7913837f5b76ece4497091ea` | `b593c186229a2468eece68c224a2876a6bc44214d66fbc3b852ac5b11e472400` |
| `btc-policy-operator` SHA-256 | `1a63e15775735540d477a2b7bf871e8efa85c7694e4a494a1d61ca1e33e3f584` | `b43a9f60ee38fa081dc8fabd4ed11b9c41db208e33effe1c9ec51e9a4bc8e79e` |
| `btc-policy-verify` SHA-256 | `78a338b13a813d1882b5e31acdc5105323b91f6dca2f1e22b869b1c599c90041` | `78a338b13a813d1882b5e31acdc5105323b91f6dca2f1e22b869b1c599c90041` |
| Drills | 1 to 8, 10, and 11 (failed) | 1, 11, 9 |
| Recorded steps (UTC) | 2026-12-26T20:37:21Z to 2026-12-27T04:17:41Z | 2026-12-27T04:27:39Z to 2026-12-27T07:45:07Z |

| Field | Value |
| --- | --- |
| Network | signet |
| Guardian VMs | Five NixOS VMs from the pinned nixpkgs on one host, each with 1 vCPU and 1,536 MiB. VMs 0 and 1 ran the Rust guardian |
| PIN slot cost | Production Argon2id settings. Guardian keys drawn in memory at each ceremony |
| Timing | `hold_secs` 300, `duress_delay_secs` 60, `epsilon_secs` 60, `combine_slack_secs` 180, `delivery_horizon_secs` 60 |
| Recovery lock | `0x00400000 \| 4` encodes 2,048 s |
| Funding | 100,000 to 200,000 valueless signet sats per funded vault. The desk wallet held 3,329,310 sats before set A and 1,435,810 before set B |

## 2. Drills

The kit wrote the tables below, and some of their words say more than it measured:

- A Hot spend is "silent" when checks once a second did not find it in the mempools and blocks of the six
  backends for 295 s of the 300 s Hold. "On its schedule" means that it was released later. The exact release
  times were not measured.
- In drill 8, "0 s into its 300 s Hold" is the rounded time from the reply to the submission to the alert.
- In drill 10 the checks lasted 10 s, with one more just before the freeze.
- In drill 11, "no PIN in any capture" means that the scan of the captures found no PIN marker.
- Drill 11 did not test the timing. With four pairs no gap of any size could have failed its check. Duress took
  longer than Normal in all four pairs of set B, which happens by luck one time in sixteen. Whether the two differ
  is open until a run of at least 30 pairs on current builds.

### Set A

| Drill | Step | Outcome | Detail |
| --- | --- | --- | --- |
| 0 | chain | ok | the desk's Bitcoin Core and one per guardian VM on signet, meshed over lan0 |
| 1 | ceremony | ok | vault a: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 3, 1, 0, 4]; nodes [2, 3] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 1 | startup | ok | five guardians of vault a serve on five VMs over TLS 1.3 on lan0; status: ATTENTION only for the Rust guardians' scan fallback; watch: ok |
| 1 | hot-spend | ok | `756122fb98ea138f65b04a13124cf117dc8894b3212c5df86801ace6567a33f4` accepted, silent for its 300 s Hold, released by the guardians and mined; it paid 2000 sat for 477 vB, at least the 2 sat/vB relay floor |
| 1 | refresh | ok | `471733a154b4817cea951ec1157fdc4750dd1f6fe90a1990e895a6af82a45bee` consolidated the vault's coins with no PIN and no Hold; it paid 5000 sat for 250 vB, at least the 2 sat/vB relay floor |
| 1 | hot-survivors | ok | `e8de7a15b35403b73dcabad8b8dd638c04c4bf1adc7af05b99bcb12f3e6d46ad` accepted by node 4, which was then killed in Hold; the four survivors released it on its schedule |
| 7 | one-lost | attention-reported | watch raised GUARDIAN_UNREACHABLE_OR_STALE and QUORUM_LOSSES_REDUCED (1 lost) and ran the hook; the request went on past the dead guardian; `708cf0e249159bd725c550afe05ffb11d4cb1a00a459141003a9be5c5527417c` mined |
| 7 | two-lost | attention-reported | watch raised QUORUM_LOSSES_REDUCED (2 lost); three guardians still released `4908b7a27e1325918c0ca26c7fd7716bf411e506d6c9fda7104c758bd52e5893` |
| 7 | quorum-lost | attention-reported | watch raised QUORUM_LOSSES_REDUCED (quorum lost); every guardian process is then dead |
| 7 | recovery | ok | two cold keys and no guardian: refused before the 2,048 s lock, then `b09c1733be19d6caabb17944942ff14c174c30020f5c6f69635cad48396689e2` confirmed |
| 2 | ceremony | ok | vault c: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [4, 1, 0, 2, 3]; nodes [1, 2] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 2 | duress-lockdown | attention-reported | a spend under the Duress PIN got the Normal answer; five guardians locked down; watch raised LOCKED_DOWN 5 times |
| 2 | standalone-escape | ok | the Escape `fcba31d5f26f61356ba1220eed4b424ad94a318d955deccf0f1b8ec0825727f3` was broadcast by the guardians and mined; the Hot never left |
| 3 | ceremony | ok | vault b: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [3, 4, 1, 0, 2]; nodes [2, 3] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 3 | escape-package | ok | the below-floor Escape `a38c4fa0900babdcd3e60d28f9301f5239f7745be358765813e06928678657f5` went to escape-wallet serve over TLS 1.3 about 61 s after T (T = the freeze + duress_delay_secs 60; export window (60, 180] s after T); its child `638c3b3061d4b4b018db55735dcb9bcb50392be98eb7c92063051ed136cf7c98` paid for both; confirmed about 826 s after T. The Escape paid 300 sat for 238 vB: at least the sealed 1 sat/vB, under the 2.00000000 sat/vB relay floor |
| 4 | ceremony | ok | vault d: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [3, 2, 4, 1, 0]; nodes [3, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 4 | netem-one | ok | netem delay 200ms 50ms loss 2% on node 1's lan0: `85a94a208a43cc1f7ef45514f3def18f54a032ee8890ac47d0b7c9d03b7ca3e9` silent in Hold, then released and mined (per_send_deadline_secs 5 and the 10 s read limit are far above the added delay) |
| 4 | netem-all | ok | netem delay 200ms 50ms loss 2% on all five lan0 links: a Hot silent in Hold then released, and a Duress spend locked all five guardians down; the Escape was mined and its Hot never left |
| 5 | ceremony | ok | vault e: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [4, 0, 2, 3, 1]; nodes [1, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 5 | partition | ok | nodes 3 and 4 cut off by nftables from the other guardians while `c556509bb96e87498fcc3a534aeea79c4afe7ad673e53858ffc5bd8bd8dd454e` was in Hold and a Duress spend arrived: no Hot broadcast across the 550 s window; the connected guardians locked down; the Escape went out |
| 6 | ceremony | ok | vault f: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 3, 4, 0, 1]; nodes [3, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 6 | backend-outage | ok | node 4's Bitcoin Core killed before T: node 4 latched Lockdown without it and the other four completed the Escape `4bb79dc1270941666ddfdb95cf9925899624c27adaab85c16f8bb7586d735e57`; node 4 then read: guardian 4 10.77.0.11:7006: serving, LOCKED DOWN, heartbeat 6 s ago, generation claimed, VAULT SCAN FALLBACK, SCAN STALLED: AUTOMATIC ESCAPE UNAVAILABLE, pending 0 |
| 8 | ceremony | ok | vault g: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [4, 3, 1, 2, 0]; nodes [2, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 8 | unrequested-pending | attention-reported | a commitment the journal does not hold (33ee164621cca68a…): watch raised UNREQUESTED_PENDING_COMMITMENT 0 s into its 300 s Hold and ran the hook; freeze under the second PIN locked five guardians down; the Hot never left and the Escape was mined |
| 10 | ceremony | ok | vault h: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [4, 1, 3, 0, 2]; nodes [1, 3] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 10 | clock-step | attention-reported | node 2's clock stepped 900 s ahead: watch raised CHANNEL_FRESHNESS_REJECT_BURST (['guardian 2']); the Hot did not leave early; a Duress spend still locked down 4 guardians; the clock was set back to within 0.62 s of the desk's |
| 11 | ceremony | ok | vault f22-0-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [4, 1, 0, 3, 2]; nodes [1, 2] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-0-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [3, 0, 1, 2, 4]; nodes [1, 2] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-1-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 0, 4, 1, 3]; nodes [1, 3] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-1-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [3, 1, 4, 0, 2]; nodes [1, 3] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-2-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [1, 0, 2, 3, 4]; nodes [0, 1] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-2-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [0, 1, 4, 2, 3]; nodes [0, 1] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-3-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 0, 4, 1, 3]; nodes [1, 3] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-3-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [4, 0, 3, 1, 2]; nodes [1, 3] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | failure | FAILED | two of the eight trials carried more guardian-to-guardian bytes than their partner: `f22-1-duress` and `f22-2-normal`. The drill compares bytes exactly, so it failed. See section 4 |

### Set B

| Drill | Step | Outcome | Detail |
| --- | --- | --- | --- |
| 0 | chain | ok | the desk's Bitcoin Core and one per guardian VM on signet, meshed over lan0 |
| 1 | ceremony | ok | vault a: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [0, 4, 2, 3, 1]; nodes [0, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 1 | startup | ok | five guardians of vault a serve on five VMs over TLS 1.3 on lan0; status: ok; watch: ok |
| 1 | hot-spend | ok | `955a2452aaddb31d29fb83e585ca906df61d1c3dd28aae7af1433b722960cbf1` accepted, silent for its 300 s Hold, released by the guardians and mined; it paid 2000 sat for 476 vB, at least the 2 sat/vB relay floor |
| 1 | refresh | ok | `d45c234a836ca48c12bc697197cfcecd19c5d0fb4a3df175136018c37ffc6d4e` consolidated the vault's coins with no PIN and no Hold; it paid 5000 sat for 249 vB, at least the 2 sat/vB relay floor |
| 1 | hot-survivors | ok | `b8cb6b7d542490f9e4cd73b2efdc5765d9d855e7f6a49e8868ccea43f12cbf92` accepted by node 4, which was then killed in Hold; the four survivors released it on its schedule |
| 11 | ceremony | ok | vault f22-0-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [1, 0, 4, 2, 3]; nodes [0, 1] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-0-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [1, 0, 3, 2, 4]; nodes [0, 1] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-1-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [4, 3, 0, 2, 1]; nodes [2, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-1-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 3, 0, 4, 1]; nodes [2, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-2-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [1, 4, 3, 0, 2]; nodes [0, 3] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-2-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [0, 4, 2, 1, 3]; nodes [0, 3] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-3-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [4, 2, 3, 0, 1]; nodes [3, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-3-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [4, 3, 2, 1, 0]; nodes [3, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | f22-wire | ok | 4 Normal/Duress pairs across the five VMs: paired serialized PSBT lengths match; guardian-to-guardian bytes equal per link in every pair; round-trip medians 739.9 and 1621.4 ms, Mann-Whitney p 0.312, KS p 0.534, permutation p 0.129; no PIN in any capture |
| 9 | ceremony | ok | vault r: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 0, 4, 3, 1]; nodes [1, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 9 | restart-refused | refused-as-expected | node 2 killed on guardian-4; a new guardian there, a new key, is refused its configuration, the same inode on the VM's tmpfs (exit 123) |
| 9 | reboot-death | fault-demonstrated | guardian-4 rebooted: its tmpfs came back empty, so node 2's configuration is gone, as its key went with its process, and the guardian is dead (ADR-0007); watch raised GUARDIAN_UNREACHABLE_OR_STALE |
| 0 | secret-scan | ok | 423 desk files hold none of the 366 scalars, PINs and credentials of the run |

### Transactions

A public explorer was asked for each transaction on 2026-12-27.

| Set | Drill | Step | Transaction | Block |
| --- | --- | --- | --- | --- |
| A | 1 | hot-spend | `756122fb98ea138f65b04a13124cf117dc8894b3212c5df86801ace6567a33f4` | 336890 |
| A | 1 | refresh | `471733a154b4817cea951ec1157fdc4750dd1f6fe90a1990e895a6af82a45bee` | 336892 |
| A | 1 | hot-survivors | `e8de7a15b35403b73dcabad8b8dd638c04c4bf1adc7af05b99bcb12f3e6d46ad` | 336893 |
| A | 7 | one-lost | `708cf0e249159bd725c550afe05ffb11d4cb1a00a459141003a9be5c5527417c` | 336894 |
| A | 7 | two-lost | `4908b7a27e1325918c0ca26c7fd7716bf411e506d6c9fda7104c758bd52e5893` | 336895 |
| A | 7 | recovery | `b09c1733be19d6caabb17944942ff14c174c30020f5c6f69635cad48396689e2` | 336899 |
| A | 2 | standalone-escape | `fcba31d5f26f61356ba1220eed4b424ad94a318d955deccf0f1b8ec0825727f3` | 336901 |
| A | 3 | escape-package | `a38c4fa0900babdcd3e60d28f9301f5239f7745be358765813e06928678657f5` | 336903 |
| A | 3 | escape-package | `638c3b3061d4b4b018db55735dcb9bcb50392be98eb7c92063051ed136cf7c98` | 336903 |
| A | 4 | netem-one | `85a94a208a43cc1f7ef45514f3def18f54a032ee8890ac47d0b7c9d03b7ca3e9` | 336906 |
| A | 5 | partition | `c556509bb96e87498fcc3a534aeea79c4afe7ad673e53858ffc5bd8bd8dd454e` | not on the chain, as required |
| A | 6 | backend-outage | `4bb79dc1270941666ddfdb95cf9925899624c27adaab85c16f8bb7586d735e57` | 336913 |
| B | 1 | hot-spend | `955a2452aaddb31d29fb83e585ca906df61d1c3dd28aae7af1433b722960cbf1` | 336935 |
| B | 1 | refresh | `d45c234a836ca48c12bc697197cfcecd19c5d0fb4a3df175136018c37ffc6d4e` | 336937 |
| B | 1 | hot-survivors | `b8cb6b7d542490f9e4cd73b2efdc5765d9d855e7f6a49e8868ccea43f12cbf92` | 336938 |

### Measurements

| Drill | Measured | Value |
| --- | --- | --- |
| 1 | Hold start to Hot broadcast and first confirmation | Exact times were `not measured`. The Hot was absent during 295 s of its 300 s Hold and confirmed later |
| 2 | Duress answer to five locked guardians, and `T` to confirmation | `not measured` |
| 3 | Package against the (60, 180] s window, and to confirmation | Taken about 61 s after `T`, confirmed about 826 s after `T`, so about 765 s after the package |
| 4 | Link shape, and Hold to release | 200 ms delay, 50 ms jitter, 2% loss, on one link and on all five. Release times were `not measured` |
| 5 | The cut and the absence of the Hot | Nodes 3 and 4 cut off. No Hot across 550 s. At least three guardians locked down; the count on each side was `not measured` |
| 6 | The outage around `T` | Node 4's Bitcoin Core was down. Node 4 locked down without it, and the Escape confirmed. The time of the outage before `T` was `not measured` |
| 7 | Deaths, spends with losses, Recovery | The alerts reported one lost, two lost and quorum lost. Hot spends confirmed with one and with two guardians lost. Recovery confirmed after the lock |
| 8 | Alert and freeze | The alert came 0 s after the reply to the submission, rounded. The freeze returned less than 300 s after that reply; its exact time was `not measured` |
| 9 | Restart and reboot | Exit 123. The configuration was gone after the reboot |
| 10 | Clock step | 900 s forward. One freshness alert, four guardians locked down. Time to Lockdown was `not measured` |
| 11 | Set A | Four pairs. Bytes differed in two pairs, on eight and on four directed links. The drill stopped before its time and marker checks |
| 11 | Set B: pairs, bytes, times, PIN markers | Four pairs, equal PSBT lengths, equal bytes on every link. Median round trips 739.9 ms (Normal) and 1,621.4 ms (Duress); Mann-Whitney p = 0.312, Kolmogorov-Smirnov p = 0.534, paired permutation p = 0.129. No PIN marker in the captures |

Four pairs are too few to show that the round trips are equal, and other work ran on the host.
A separate local audit (`tests/regtest/f22.sh`) of the Lean guardian reported no byte difference over 32 pairs
and no surface with p < 0.001.

## 3. Alerts

The counts are the lines of the drills' `watch` logs. Each poll starts with fresh alert state, so drill 7 raises
a new alert for a guardian that an earlier poll already found down.

| Class | Raised | Cleared | Without a hook entry | Explained by |
| --- | --- | --- | --- | --- |
| `GUARDIAN_UNREACHABLE_OR_STALE` | 7 | 0 | 0 | drills 7 and 9 |
| `QUORUM_LOSSES_REDUCED` | 4 | 0 | 0 | drills 7 and 9 |
| `LOCKED_DOWN` | 10 | 0 | 0 | drills 2 and 8 |
| `RECOVERY_PATH_SPEND` | 0 | 0 | 0 | not raised. Monitoring did not run during the Recovery in drill 7 |
| `CHANNEL_FRESHNESS_REJECT_BURST` | 1 | 0 | 0 | drill 10 |
| `UNREQUESTED_PENDING_COMMITMENT` | 1 | 0 | 0 | drill 8 |

Each of the 23 raised alerts has one identical entry in the hook logs. These are the drills' alerts; section 6 has the soak's.

## 4. Findings

None of these has a public tracker entry.

| Priority | Found by | What happened | Status |
| --- | --- | --- | --- |
| P1 | Local rehearsal | `watch` could raise `UNREQUESTED_PENDING_COMMITMENT` for the operator's own spend, because the journal was written after the request | Fixed in `d177628` before set A. No such false alert in either set |
| P1 | Reading the Lean import against the specification during the run | A coin spent while the wallet import ran could stay in the guardian's list. Guardians still check each coin by name before they sign | Fixed in `065ff4a`, used in set B |
| P1 | Reading the source after the drills; reproduced on the policy core, not on the running program | A signed Hot spend expires without confirming. If so many guardians signed it that the others cannot reach the threshold, a later Hot spend or Refresh of that coin is accepted and never gets enough signatures. The coin can then leave only by the Escape after Lockdown or by Recovery | Open in `85b9041` |
| P1 | Reading the source after the drills; reproduced on the policy core, not on the running program | For the same reason, a Refresh that is stuck at a low fee cannot be replaced by one with a higher fee. The replacement is accepted and never signed, while the Recovery lock keeps running | Open in `85b9041` |
| P1 | Reading the source after the drills; reproduced on the policy core, not on the running program | The Rust guardian ages its Hot window by wall time alone. If the clocks of enough guardians to sign step forward by a whole window, a second full budget can be spent too early | Open in `85b9041` |
| none | Drill 11 on set A | Bytes between guardians differed in two pairs. See below | Failed on set A. Set B met the checks |

The Rust repository also has a baseline guardian, a loopback demonstration that refuses mainnet. This run did
not use it. The same review found five more P1 defects there. Use it only with valueless test coins.

**Drill 11 on set A.** The two trials with extra bytes also had repeated connections: the captures show 24 connections
between guardians in `f22-1-duress` and 22 in `f22-2-normal`. The other six trials, and all eight of set B, had 20.
The longest connections of the two trials lasted 5.0 s and 5.2 s; the send deadline is 5 s. The cause is not established.
The load of the host, which other work shared, was not recorded.

One affected trial used the Duress PIN and the other the Normal PIN. This is too little to show or to rule out a link
with the PIN.

## 5. Teardown

| Check | Result |
| --- | --- |
| Teardown exit status | `down.sh` exited 0, between 08:11:27Z and 08:11:28Z on 2026-12-28 |
| Pilot VMs running | Five before the teardown and none after |
| Pilot state | Kept until this report is published. Then the VM disks, the vault files and the desk wallet are to be deleted, and the run records kept |
| Coins left | 250,000 sats in the soak vault. The teardown sent no transaction |
| Secret scan | Set B: none of the 366 keys, PINs and credentials of the run was found in 423 desk files. The scan leaves out the private key folder and the desk backend's data. Set A stopped at drill 11, before its scan, and the soak has no scan: neither was checked |

## 6. One-day soak

The soak used one vault on the same five VMs and the builds of set B. The first checkpoint began at
2026-12-27T08:06:51Z and the last at 2026-12-28T08:06:52Z. Three deposits of 100,000 sats
funded the vault, all in block 336948.

| Field | Value |
| --- | --- |
| Checkpoints | 25, at the start and then hourly. 25 passed and 0 failed |
| Guardians serving | All five at 25 of 25 checkpoints |
| Monitoring alerts | 0 raised |
| Chain tips | The six backends agreed at the start of every checkpoint, from block 336948 to 337095 |
| Balance | 250,000 sats at the end, computed: 5 Hot spends of 5,000 sats with a 2,000 sat fee, 3 Refreshes with a 5,000 sat fee |

| Hour | Action | Outcome | Transaction | Block |
| --- | --- | --- | --- | --- |
| 4 | Hot spend | ok | `cefb4ea505cfefce36c68c2579a277323fea298c9d0ed5f33bf77fa5d064be50` | 336976 |
| 6 | Refresh | ok | `96b52982e908d847948656c346197df3b4bb386ba34eec1f521942f01871ae1e` | 336986 |
| 8 | Hot spend | ok | `42acffa45afe769cfb0b72a77bedc80a5c3b0cc51b7861d100a0f23baba22bfb` | 337001 |
| 12 | Hot spend | ok | `5b82bae8974619aa2720075aad341b392d0ba8a41db014e81e81ba3564cbb561` | 337022 |
| 14 | Refresh | ok | `04ba23f20fbc44fa2aa2751407d61afb8951098e382da9d1a26bb367600ce854` | 337035 |
| 16 | Hot spend | ok | `e5e5c9d0859071e2fb0e7639440d50312dfeec59203bf22c1734382be1006e1b` | 337046 |
| 20 | Hot spend | ok | `ea68519053304e827e1894d27f4c236c198312b020e00b4d6eca126c98c9e453` | 337072 |
| 22 | Refresh | ok | `408e971782b12706e0f7269e094d9718129ea4546e948da3dc0946fd90ae5799` | 337084 |

## 7. Limits

- All five VMs shared one host and one virtual network. Separate hosts, sites and operators were not tested.
- Set B repeated drills 1 and 11 and ran drill 9 for the first time. Drills 2 to 8 and 10 ran only on set A.
- The soak covers ordinary Hot spends and Refreshes of one vault, looked at once an hour. It injected no fault and had no Duress and no Recovery.
- A signed spend that never confirms, a stuck Refresh and a clock step across the Hot window were not tested.
- Other projects loaded the host during the soak. That load was not recorded with the checkpoints.
- An import of the vault's history that lasts hours was not tested on a public network.
- This is a test with valueless coins. It is not a permission to hold real funds.
