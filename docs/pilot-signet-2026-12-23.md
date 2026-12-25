# Public signet pilot, 2026-12-23 to 2026-12-25

All eleven drills passed on public signet with two Rust guardians and three Lean guardians.
A one-day soak followed. It completed all 25 checkpoints and returned a failure result because a full
UTXO scan timed out during Hot spend planning at hour 16 ([section 6](#6-one-day-soak)).
The deadline was then fixed, and drill 1 passed on the fixed build ([section 7](#7-repeat-of-drill-1-on-the-fix)).
This report follows the [pilot report template](pilot-signet-report.md).

Drills 1, 4, 5, 8 and 9 ran first as the smoke run. Drills 2, 3, 6, 7, 10 and 11
followed on the same VMs and binaries. Between them, one start asked for all eleven again and stopped at the funding
check, before any drill, because the desk wallet was 1,359 sats short.

## 1. Run

| Field | Value |
| --- | --- |
| Commit, Lean | Built from `5df9ba4142b7f5867e86c2a84df682bad853a059`. Published `main` at `b5cdafb5fb3b4621d3e0107ab6544a10fa703936` has the same source files. |
| Commit, Rust | Built from `ad10bfc933dbf09411576647d463606872406e94`, also the published `main` at the time of review. |
| `btc-policy-node` SHA-256 | `54111abbf539c0b37cc5c7e2623f6d965216ac83589b7f46e2bd972d182a4b20` |
| `btc-policy-node-rs` SHA-256 | `c413f6b227532c0159fd4b7f220011d39d1094abea320e5018387fe93bfdaed4` |
| `btc-policy-operator` SHA-256 | `0b70901d996838817c74bbce76334ec4dc3f81659725cec6030e464a88dc6e0a` |
| `btc-policy-verify` SHA-256 | `78a338b13a813d1882b5e31acdc5105323b91f6dca2f1e22b869b1c599c90041` |
| Network | signet |
| Smoke (UTC) | 2026-12-23T18:36:27Z to 2026-12-23T21:00:41Z. Recorded steps span 18:37:38Z to 21:00:35Z. |
| Other six drills (UTC) | 2026-12-23T21:03:01Z to 2026-12-24T02:55:38Z. Recorded steps span 2026-12-23T21:04:10Z to 2026-12-24T02:55:22Z. |
| Guardian VMs | Five NixOS VMs built from the pinned nixpkgs on one host, each with 1 vCPU and 1,536 MiB |
| Guardian programs | VMs 0 and 1 ran `btc-policy-node-rs`. VMs 2, 3 and 4 ran `btc-policy-node`. |
| PIN slot cost | Production Argon2id settings. Guardian keys drawn in memory at each ceremony. |
| Timing | `hold_secs` 300, `duress_delay_secs` 60, `epsilon_secs` 60, `combine_slack_secs` 180, `delivery_horizon_secs` 60 |
| Recovery lock | `0x00400000 \| 4` encodes 2,048 s |
| Funding | Funded vaults received 100,000 to 200,000 sats each. Drill 9 required no funding. The desk started with 2,644,116 spendable sats and logged funding transaction `2ef31c859bf200b2d4a1550872785c4f15153d4236d3670017fe57359ef4cf83` in block 336455. The faucet source was `not measured`. |

## 2. Drills

The steps from both records appear in run order. Hot absence refers to the monitored mempools and chain during the stated check.

| Drill | Step | Outcome | Detail |
| --- | --- | --- | --- |
| 0 | chain | ok | The desk and each of the five guardian VMs ran Bitcoin Core on signet with LAN peering. |
| 1 | ceremony | ok | For vault a, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [0, 2, 4, 1, 3]). Rust ran on nodes [0, 3]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 1 | startup | ok | Five guardians of vault a started on five VMs. The status check succeeded and monitoring raised no alerts. |
| 1 | hot-spend | ok | `f7351b635507df710669dc65267dbca038343a75214f88562e56fff55f082f91` was accepted and absent during the 295 s observation after submission, then observed and confirmed. It paid 2,000 sat for 477 vB, at least the 2 sat/vB relay floor. |
| 1 | refresh | ok | `d6f27de54d19e58eec1984e0762ce804efc7de9a944c41fac28e555ddd9865bf` was submitted without a PIN, observed within the release wait and confirmed. Exact release delay was `not measured`. It paid 5,000 sat for 250 vB, at least the 2 sat/vB relay floor. |
| 1 | hot-survivors | ok | `97a803d0c26e6e4cd8409af21f248d6c381a78d7c59a5ff926996a8dfa8f1ccd` was accepted by node 4 and relayed before node 4 was killed. The Hot was absent during the 295 s observation after the kill, then observed and confirmed with four guardians running. |
| 4 | ceremony | ok | For vault d, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [1, 2, 0, 4, 3]). Rust ran on nodes [0, 2]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 4 | netem-one | ok | Node 1's LAN egress was configured with 200 ms delay, 50 ms jitter and 2% loss. Hot `0ad67c9bbb7b0b956368122f565772cf5345e0752ad5b2ca6784e7dee361e33f` was absent during the 295 s observation, then observed and confirmed. |
| 4 | netem-all | ok | With the same settings on all five LAN interfaces, a Hot was absent during the 295 s observation, then observed and confirmed. A subsequent Duress spend locked down all five guardians. Its Escape confirmed and its Hot was absent at the follow-up check. |
| 5 | ceremony | ok | For vault e, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [2, 4, 3, 1, 0]). Rust ran on nodes [3, 4]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 5 | partition | ok | With Hot `bd7e7e1c6712192e90dc81364fa77cc08e37531fa468741b63d4cc7cff183167` pending, traffic between nodes 3 and 4 and the other three guardians was blocked. The desk remained reachable and node 1 accepted the freeze. The Hot was absent in the 550 s observation and at least three guardians reported Lockdown before healing. The Escape was observed and confirmed after healing. The Hot was absent at the follow-up check. |
| 8 | ceremony | ok | For vault g, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [1, 4, 3, 0, 2]). Rust ran on nodes [0, 3]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 8 | unrequested-pending | attention-reported | Monitoring raised `UNREQUESTED_PENDING_COMMITMENT` for an unjournaled commitment (`04994abf22e85db3…`) about 1 s after submission returned and ran the hook. A freeze under the second PIN completed within the 300 s bound from that reply. All five guardians reported Lockdown. The Hot was absent during a subsequent 305 s observation and at the check after the Escape confirmed. |
| 9 | ceremony | ok | For vault r, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [4, 1, 2, 3, 0]). Rust ran on nodes [1, 4]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 9 | restart-refused | refused-as-expected | Node 2 was killed on VM 2. A new guardian process refused to start with the previous configuration path, reporting that the generation had already run and exiting 123. Configuration inode identity was `not measured`. |
| 9 | reboot-death | fault-demonstrated | VM 2 rebooted and its boot ID changed. Node 2's configuration was absent at the checked path after reboot. Monitoring raised `GUARDIAN_UNREACHABLE_OR_STALE` for node 2 and `QUORUM_LOSSES_REDUCED` at level `1 lost`. |
| 0 | secret-scan | ok | No marker for the 186 inventoried values was found in 188 scanned desk files. |
| 0 | chain | ok | The desk and each of the five guardian VMs ran Bitcoin Core on signet with LAN peering. |
| 2 | ceremony | ok | For vault c, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [1, 4, 2, 3, 0]). Rust ran on nodes [0, 4]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 2 | duress-lockdown | attention-reported | The Duress submission returned the expected Normal acceptance prefix (`node 3 accepted`). All five guardians reported Lockdown and monitoring raised five `LOCKED_DOWN` alerts. |
| 2 | standalone-escape | ok | Escape `38c9a16362658939606abf33117fc6fc0014bbd3bfc4fff2e15a003c925417c3` was observed and confirmed. The Hot was absent at the check after confirmation. |
| 3 | ceremony | ok | For vault b, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [0, 4, 1, 2, 3]). Rust ran on nodes [0, 2]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 3 | escape-package | ok | The escape wallet reported a package with parent `0cf27f511d5ea7f7acb9581e3e606339d7ca7fe5bd7a4fc40de797e85c4305f2` and child `f438186e18fcc2b9f2f32871bdf8aa4457f5e773eb929aef47e2f20bf875dbeb`. Both confirmed. The parent paid 300 sat for 238 vB, above the sealed 1 sat/vB floor and below the desk's 2 sat/vB minimum relay fee. The Hot was absent when the package was reported. |
| 6 | ceremony | ok | For vault f, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [1, 3, 0, 2, 4]). Rust ran on nodes [0, 2]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 6 | backend-outage | ok | Node 4's Bitcoin Core was killed after the Duress submission returned and stayed down through confirmation of Escape `2c49f867d91e76dce1aa58ffdbef1ab3393a2c9ac5161d5fe207f8de8861bc5e`. All five guardians reported Lockdown before the backend restarted. Node 4 at `10.77.0.14:7003` reported `VAULT SCAN FALLBACK`, a heartbeat 9 s old and zero pending commitments. The Hot was absent at the follow-up check. |
| 7 | ceremony | ok | For vault a, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [3, 1, 2, 4, 0]). Rust ran on nodes [1, 4]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 7 | startup | ok | Five guardians of vault a started on five VMs. The status check succeeded and monitoring raised no alerts. |
| 7 | hot-spend | ok | `9d00bb3311a69c9477e29a75e8fcc551a44970d07d5a5ed8b19007a518896a99` was accepted and absent during the 295 s observation after submission, then observed and confirmed. It paid 2,000 sat for 477 vB, at least the 2 sat/vB relay floor. |
| 7 | refresh | ok | `f9bbe3dc7997fa18cb77f1e4d007659e8080d3b3d0a78b6906b8d8df4ecffd62` was submitted without a PIN, observed within the release wait and confirmed. Exact release delay was `not measured`. It paid 5,000 sat for 250 vB, at least the 2 sat/vB relay floor. |
| 7 | hot-survivors | ok | `3ad0984abc37063a36e1398537c294270708ba21ef8b6afe98bc518ab5ea64e8` was accepted by node 4 and relayed before node 4 was killed. The Hot was absent during the 295 s observation after the kill, then observed and confirmed with four guardians running. |
| 7 | one-lost | attention-reported | Monitoring raised `GUARDIAN_UNREACHABLE_OR_STALE` and `QUORUM_LOSSES_REDUCED` at level `1 lost` and ran the hook. Node 0 accepted the request after node 4 gave no answer. Hot `cf11e22a3648bd7c0839306d7031f958db87c33dbdaa0af6db151a0db9101ee7` confirmed. |
| 7 | two-lost | attention-reported | Monitoring raised `QUORUM_LOSSES_REDUCED` at level `2 lost`. Hot `8de6d75982195c098ad756a97f67be9c9b863fd5f4f64eb247157d950b6a7d9f` was observed and confirmed with three guardians running. |
| 7 | quorum-lost | attention-reported | Monitoring raised `QUORUM_LOSSES_REDUCED` at level `quorum lost` after the third guardian was killed. The two remaining guardian processes were then stopped. |
| 7 | recovery | ok | With two cold signatures and all guardian processes stopped, the early broadcast request failed with a lock-maturity refusal. After waiting for median time past to advance, Recovery `1791a79ab731c7f0de9529f31967b0067d5e1088d6114f10ce4ca337e4d426fd` confirmed. |
| 10 | ceremony | ok | For vault h, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [2, 0, 1, 4, 3]). Rust ran on nodes [1, 2]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 10 | clock-step | attention-reported | Node 2's clock was stepped forward by 900 s. Monitoring reported one freshness reject for node 2 at a threshold of one. After the alert the Hot was absent in a 10 s observation and at a follow-up check before the freeze. After the freeze, the first status meeting the threshold showed three locked guardians. The restored clock offset read 0.06 s in absolute value, rounded to two decimals. |
| 11 | ceremony | ok | For vault f22-0-normal, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [3, 2, 1, 0, 4]). Rust ran on nodes [2, 3]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 11 | ceremony | ok | For vault f22-0-duress, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [2, 3, 0, 1, 4]). Rust ran on nodes [2, 3]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 11 | ceremony | ok | For vault f22-1-duress, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [2, 4, 3, 0, 1]). Rust ran on nodes [3, 4]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 11 | ceremony | ok | For vault f22-1-normal, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [2, 4, 3, 1, 0]). Rust ran on nodes [3, 4]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 11 | ceremony | ok | For vault f22-2-normal, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [4, 3, 2, 0, 1]). Rust ran on nodes [3, 4]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 11 | ceremony | ok | For vault f22-2-duress, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [3, 4, 2, 1, 0]). Rust ran on nodes [3, 4]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 11 | ceremony | ok | For vault f22-3-duress, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [4, 2, 3, 0, 1]). Rust ran on nodes [3, 4]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 11 | ceremony | ok | For vault f22-3-normal, five guardians drew their keys and initialized their PIN slots in memory, then endorsed on their own VMs (nodes on VMs [4, 3, 2, 1, 0]). Rust ran on nodes [3, 4]. The desk sealed and verified the ceremony. Filled configurations stayed on each VM's memory-backed filesystem. |
| 11 | f22-wire | ok | Four pre-deadline Normal/Duress pairs ran across the five VMs, matching guardian implementations by node within each pair. Serialized PSBT lengths matched, as did captured TCP payload byte totals by directed guardian link on the vault port, counting retransmitted bytes once. No searched PIN marker was found in the eight captures. |
| 0 | secret-scan | ok | No marker for the 476 inventoried values was found in 566 scanned desk files. |

The freeze-relative timings in drill 3 use the desk's timestamp immediately before submitting
the freeze plus the sealed 60 s Duress delay as the reference for `T`. Confirmation timings
include waiting for a public signet block. Block inclusions and the public explorer's result
for drill 5 were checked on 2026-12-24.

| Drill | Measured | Value |
| --- | --- | --- |
| 1 | Hold start to Hot broadcast and first confirmation | The Hot was absent during the 295 s observation after submission returned. Exact elapsed times from Hold start were `not measured`. First confirmed in block 336457. |
| 2 | Duress reply to all five locked and `T` to first Escape confirmation | Both elapsed times were `not measured`. Monitoring logged all five locked at 2026-12-23T21:31:19Z. The Escape confirmed in block 336472, with header timestamp 2026-12-23T21:34:48Z. |
| 3 | Package report relative to `T` and time from package report to confirmation | The desk read the package event about 61 s after its reference for `T`, within the configured (60, 180] s export window on that reference. Exact guardian export and wallet receipt times were `not measured`. Both confirmed in block 336474, observed about 495 s after the reference for `T` and about 434 s after the package event. |
| 4 | Link settings and Hold-to-release time under each setting | Configured 200 ms delay, 50 ms jitter and 2% loss, on one LAN interface and then on all five. Each Normal Hot was absent during its 295 s observation and later confirmed. Exact Hold-to-release times and actual link delay and loss were `not measured`. |
| 5 | Partition, Hot observation and Lockdown counts | Nodes 3 and 4 were isolated from nodes 0, 1 and 2. The Hot was absent across 550 s of observation and at the follow-up check. A public explorer did not know the txid after the run. At least three guardians reported Lockdown during the partition. Counts by side and pre-heal Escape broadcast time were `not measured`. |
| 6 | Backend outage relative to `T`, Lockdown and Escape confirmation | The kill time relative to `T` and individual Escape signers were `not measured`. The backend was down when node 4 reported Lockdown and the Escape had confirmed in block 336476. |
| 7 | Loss alerts, spends with one and two guardians lost, and Recovery after the lock | `1 lost`, `2 lost`, and `quorum lost` appeared at 2026-12-23T23:32:22Z, 2026-12-24T00:02:06Z and 2026-12-24T00:24:06Z. The two Hot spends confirmed in blocks 336484 and 336485. The 2,048 s Recovery lock uses chain median time past. Recovery confirmed in block 336490. |
| 8 | Alert timing and time to freeze | About 1 s from the submission reply to alert detection, rounded in the record. Exact Hold-start-to-alert and alert-to-freeze times were `not measured`. The five `LOCKED_DOWN` alerts were logged 62 s after the unrequested-commitment alert. |
| 9 | Restart exit status and post-reboot configuration | Exit 123. The previous configuration was absent at its path after reboot. Other contents of the guardian filesystem after reboot were `not measured`. |
| 10 | Clock step, freshness alert and time to Lockdown | 900 s forward. The alert logged one reject for node 2 in its 300 s window. Exact time to Lockdown and whether the remaining two guardians subsequently locked were `not measured`. |
| 11 | Paired PSBT lengths, captured payload totals, round trips and PIN markers | Four pairs. Each submitted Hot PSBT serialized to 517 bytes and each Escape PSBT to 473 bytes. Payload totals differed by zero bytes on each observed directed link within a pair. Median round trips were 708.9 ms for Normal and 825.3 ms for Duress. Mann–Whitney p = 0.885, Kolmogorov–Smirnov p = 0.534, paired permutation p = 0.623. The scan found zero markers in raw, hexadecimal or Base64 form. |

Drill 11 used a p-value threshold of 0.001. Four pairs provide a limited sample for comparing
round-trip timing. The separate regtest audit defaults to 32 pairs. Concurrent host workload
was `not measured`. The five VMs shared one host and one virtual network. Separate hosts,
sites and operators were outside this run's scope.

## 3. Alerts

The counts cover the recorded monitoring sessions. Each poll starts with fresh alert state,
so drill 7 raises a new alert when it observes a guardian that was already down at an earlier poll.

| Class | Raised | Cleared | Hook failures | Explained by |
| --- | --- | --- | --- | --- |
| `GUARDIAN_UNREACHABLE_OR_STALE` | 7 | 0 | 0 | drill 7, 9 |
| `QUORUM_LOSSES_REDUCED` | 4 | 0 | 0 | drill 7, 9 |
| `LOCKED_DOWN` | 10 | 0 | 0 | drill 2, 8 |
| `RECOVERY_PATH_SPEND` | 0 | 0 | 0 | not raised |
| `CHANNEL_FRESHNESS_REJECT_BURST` | 1 | 0 | 0 | drill 10 |
| `UNREQUESTED_PENDING_COMMITMENT` | 1 | 0 | 0 | drill 8 |

Each raised alert had a matching hook entry. Monitoring did not run during the Recovery in
drill 7, so that drill did not exercise `RECOVERY_PATH_SPEND`.

## 4. Findings

The two drill records contain 46 completed steps and zero failed steps. The drills recorded no guardian
defect. The soak checks observed no guardian failure and recorded one operator defect.

| Id | Priority | Found by | What happened | Status |
| --- | --- | --- | --- | --- |
| `bpl-fd17` | P1 | Soak, hour 16 | The full UTXO scan used the 60 s deadline for an ordinary read and timed out. `OPR-50` allows 600 s for this scan. Planning stopped before submission to any guardian. | Fixed in `f799d328cd8649d1c180eb6a243f42bda4e95a72`. Three transactions, two of them Hot spends, confirmed on signet with that build (section 7). |

## 5. Teardown

| Check | Result |
| --- | --- |
| Teardown exit status | 0. The pre- and post-teardown process counts were recorded at 2026-12-25T03:41:35Z and 2026-12-25T03:41:39Z. |
| Pilot VMs running | Five before teardown and zero after. |
| Pilot state | Retained. Soak cleanup had already removed the temporary operator key files. |
| Secret scan coverage | The recorded scans cover the drill runs. They found zero markers for 186 inventoried values in 188 smoke files and for 476 inventoried values in 566 files from the other six drills. The scans excluded the private key directory and desk backend data. |

## 6. One-day soak

The soak used one vault on the existing pilot VMs, with Rust guardians at nodes 0 and 1 and Lean
guardians at nodes 2, 3 and 4. The first checkpoint began at 2026-12-24T03:38:26Z and the last
began at 2026-12-25T03:38:26Z. Cleanup began at 2026-12-25T03:39:05Z, and the run ended at
2026-12-25T03:39:17Z. Three deposits of 100,000 sats funded the vault, all confirmed in block 336504.

| Field | Value |
| --- | --- |
| Checkpoints | 25, scheduled at the start and hourly through hour 24. Of these, 24 passed and one failed. |
| Guardians serving | All five reported serving at every checkpoint, including hour 16 before the spend attempt. |
| Monitoring alerts | Zero recorded. |
| Chain tips | All six backends agreed on the tip at the initial sync check of each checkpoint. Recorded heights ranged from 336505 to 336642. |
| Balance | 257,000 sats at the end. Four Hot spends paid out 5,000 sats each with a 2,000 sat fee, and three Refreshes paid a 5,000 sat fee each. |

Eight checkpoints attempted a transaction. Seven transactions confirmed. During the 295 s observation after each
successful Hot submission, polling found the spend in neither the monitored mempools nor the blocks seen
by the monitored backends. Each spend was subsequently observed and confirmed. A public chain check
on 2026-12-25 confirmed the deposits and the seven successful transactions below.

| Hour | Action | Outcome | Transaction | Block |
| --- | --- | --- | --- | --- |
| 4 | Hot spend | ok | `c04022361370db0eec7e59dfcd5fa85dc4c8f98d643418318bb50d0b0b1198be` | 336530 |
| 6 | Refresh | ok | `60924ec48ac4ec2cbb87b99af0b55a2386eebea2f6503a5a86af38c5e4a96164` | 336539 |
| 8 | Hot spend | ok | `45237928eaccef6a01c5210f935f90b930c299caa1585f72f5420ae1b1efe714` | 336550 |
| 12 | Hot spend | ok | `c0a4960b6d41c271d39293a5b5913137feab0d7814958ec629a9cc7dad4531c6` | 336573 |
| 14 | Refresh | ok | `56bd8027b143af3af62c779591fa3b5ca7faa342eede4974bca849aa372f272a` | 336583 |
| 16 | Hot spend | FAILED | Refused before submission | none |
| 20 | Hot spend | ok | `09547d48f19219f01078fc65e1738caa88208679a5f7d9e80a64af23e8871a0d` | 336620 |
| 22 | Refresh | ok | `d6ffa69ee7205c71a7d4c7d3861a0e9a59f6c28fce884973c986b56ec91da0fe` | 336630 |

The failed checkpoint is `bpl-fd17` in section 4. The eight later checkpoints passed, including one Hot
spend and one Refresh. The run recorded no restart or setup change. Concurrent workload was not measured.

Each checkpoint scheduled at most one transaction, and the soak scheduled no fault injection. The
retirement plan recorded 257,000 signet sats still in the vault. Teardown sent no retirement transaction.

## 7. Repeat of drill 1 on the fix

Drill 1 ran again on public signet on 2026-12-25 with five guardians on five VMs. Three guardians,
the operator and the verifier used binaries built from `f799d328cd8649d1c180eb6a243f42bda4e95a72`.
Two guardians used the Rust implementation. The fix gives the full UTXO scan a 600 s deadline and
keeps the 60 s deadline for ordinary operator reads. Recorded steps span 2026-12-25T05:34:40Z to
2026-12-25T06:37:24Z. All seven steps passed.

| Build artifact | SHA-256 |
| --- | --- |
| Guardian from the fix commit | `abfcdec08a88b6dac1a84ac644d9a0ba9021bf39a7e0882266a15770d5100447` |
| Rust guardian | `c413f6b227532c0159fd4b7f220011d39d1094abea320e5018387fe93bfdaed4` |
| Operator | `ff954075209079cf764db1cd41e15adf0bd55024c4b50bda056391b94b665cf5` |
| Verifier | `78a338b13a813d1882b5e31acdc5105323b91f6dca2f1e22b869b1c599c90041` |

| Step | Outcome | Transaction | Block |
| --- | --- | --- | --- |
| Hot spend | ok | `a997cf5b3909979e112859a553e3546c14741a184ec686ce230ea748279a90eb` | 336658 |
| Refresh | ok | `1c6a4a2a22680e24610f48dade2178c4ddbdf080a634f6e94c564ce10192fd98` | 336660 |
| Hot spend, one guardian killed during its Hold | ok | `a45732c5b43c6593dc6dadb3fb85d04cc1abc25981de3ea3a8831e62423790bc` | 336661 |

A public chain check on 2026-12-25 confirmed all three. The secret scan reported no matches for
42 inventoried values across 41 desk files.

The run record provides no scan durations. A controlled-clock regression test simulates a scan
taking 60,001 ms. It failed with the old deadline and passed with the fix. The one-day soak result
in section 6 is from the earlier build.
