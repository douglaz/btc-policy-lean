# Public signet run, 2026-12-31 to 2027-01-01

This is the third public signet run of the pilot, with two Rust guardians and three Lean guardians. One set of
builds passed all eleven drills. One vault then served for one day, with a look each hour: 25 looks, none failed.

The three P1 defects that the [second run](pilot-signet-2026-12-26.md) left open in the Rust guardian were repaired
before this run, in `cfbbfa2` and `854c343`. This run did not exercise those cases on signet.

These builds still set a vault up with files. Later versions do it through the coordinator, and refuse a folder of another user.
This report follows the [pilot report template](pilot-signet-report.md).

## 1. Run

| Field | Value |
| --- | --- |
| Commit, Lean | `0f73c7c0ae05fb8653f1fa4c7afed46a9ea18f4f` |
| Commit, Rust | `fae33e4f6d5c99f93b100ad8137d6047a2f6a0b1` |
| Commit, pilot kit | `6ead408f79155855c0376c9dc3b282425c31d739` |
| `btc-policy-node` SHA-256 | `b929641cea6eb2db0a7032f9c96510cea8273b48091087f08be360eb21697452` |
| `btc-policy-node-rs` SHA-256 | `1f6ff9fee1822d6370626bda7b5fcb8371c6b5f63ae3974372683637ad2fabdf` |
| `btc-policy-operator` SHA-256 | `2adf05008df8630b5ef347f786c3477dfe54cc8fedc0261389125fe7f71a4195` |
| `btc-policy-verify` SHA-256 | `d2b1abf397f094cc6e24d2683cc07dadb3abdefa5c5087550ea5dd42f08323a3` |
| Network | signet |
| Recorded steps (UTC) | 2026-12-31T12:10:33Z to 2026-12-31T20:00:48Z, 39 steps |
| Guardian VMs | Five NixOS VMs from the pinned nixpkgs on one host, each with 1,536 MiB. VMs 0 and 1 ran the Rust guardian |
| PIN slot cost | Production Argon2id settings. Guardian keys drawn in memory at each ceremony |
| Timing | `hold_secs` 300, `duress_delay_secs` 60, `epsilon_secs` 60, `combine_slack_secs` 180, `delivery_horizon_secs` 60 |
| Recovery lock | `0x00400000 \| 4` encodes 2,048 s |
| Funding | Valueless signet sats in deposits of 100,000. The desk wallet held 2,100,000 sats at the start |
| Host load | 8.2 to 39.8 over one minute at the steps. Other work shared the host |

## 2. Drills

The kit wrote this table. In drill 11, "no PIN in any capture" means that the scan of the captures found no PIN marker.

| Drill | Step | Outcome | Detail |
| --- | --- | --- | --- |
| 0 | chain | ok | the desk's Bitcoin Core and one per guardian VM on signet, meshed over lan0 |
| 1 | ceremony | ok | vault a: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [0, 4, 2, 3, 1]; nodes [0, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 1 | startup | ok | five guardians of vault a serve on five VMs over TLS 1.3 on lan0; status: ok; watch: ok |
| 1 | hot-spend | ok | `246bd53bf607b759b0da7f1a11e67b25ed861960b53d57c50cef1157ee8db893` accepted with a Hold of 300 s; broadcast at none of 292 checks over 295 s from its acceptance, then broadcast and mined; it paid 954 sat for 476 vB, at least the 2 sat/vB relay floor |
| 1 | refresh | ok | `1ae33045fab413b6b1b20f4d8299d69aec970a46fd8360871ea6d13dd94419e1` consolidated the vault's coins with no PIN and no Hold; it paid 500 sat for 249 vB, at least the 2 sat/vB relay floor |
| 1 | hot-survivors | ok | `83fda46f468aaa006f687488c0174c724d55306e8f6a28991d247fe92ac9427b` accepted by node 4, which was then killed in Hold; broadcast at none of 292 checks over 295 s from the kill, then broadcast and mined with the four survivors up |
| 7 | one-lost | attention-reported | watch raised GUARDIAN_UNREACHABLE_OR_STALE and QUORUM_LOSSES_REDUCED (1 lost) and ran the hook; the request went on past the dead guardian; `54f020e29ecc0e20bdb972eda67473b22a5b3f04021666e7b858c07f1b26d1e3` mined |
| 7 | two-lost | attention-reported | watch raised QUORUM_LOSSES_REDUCED (2 lost); three guardians still released `f7a2b4d565fc9b406edf36a7e6d53e22bdf7d689a15dfb81913d5519fbee7c41` |
| 7 | quorum-lost | attention-reported | watch raised QUORUM_LOSSES_REDUCED (quorum lost); every guardian process is then dead |
| 7 | recovery | ok | two cold keys and no guardian: refused before the 2,048 s lock, then `af308365770c002dd2b07726bf282cd05a66d485906023c4eba6af234587dc52` confirmed |
| 2 | ceremony | ok | vault c: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 0, 1, 3, 4]; nodes [1, 2] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 2 | duress-lockdown | attention-reported | a spend under the Duress PIN got the Normal answer; five guardians locked down; watch raised LOCKED_DOWN 5 times |
| 2 | standalone-escape | ok | the Escape `d55547e6b0a134b569858000071728ae989e0525678dcbbf20d226e7fdb01aba` was broadcast by the guardians and mined; the Hot never left |
| 3 | ceremony | ok | vault b: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 3, 4, 1, 0]; nodes [3, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 3 | escape-package | ok | the below-floor Escape `7fed74b1a1e5685a5258574f6da662d4c0561099d8239cffb1414dc0f3951623` went to escape-wallet serve over TLS 1.3 about 61 s after T (T = the freeze + duress_delay_secs 60; export window (60, 180] s after T); its child `0e37fabc88aea9d84690ff2582b40fbdd71323302a5c128eaf1c7e727d39ca16` paid for both; confirmed about 1231 s after T. The Escape paid 238 sat for 237 vB: at least the sealed 1 sat/vB, under the 2.00000000 sat/vB relay floor |
| 4 | ceremony | ok | vault d: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [4, 2, 0, 3, 1]; nodes [2, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 4 | netem-one | ok | netem delay 200ms 50ms loss 2% on node 1's lan0: `f27139395a8811fc4ea77dca7d3266b518888c48c43dfda8359ff50ef6e3d0d5` silent in Hold, then released and mined (per_send_deadline_secs 5 and the 10 s read limit are far above the added delay) |
| 4 | netem-all | ok | netem delay 200ms 50ms loss 2% on all five lan0 links: a Hot silent in Hold then released, and a Duress spend locked all five guardians down; the Escape was mined and its Hot never left |
| 5 | ceremony | ok | vault e: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 0, 4, 3, 1]; nodes [1, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 5 | partition | ok | nodes 3 and 4 cut off by nftables from the other guardians while `8e942bd7423402629c339c60d8f01e4f0934f58a0d0233a47900c1dc12648462` was in Hold and a Duress spend arrived: no Hot broadcast across the 550 s window; the connected guardians locked down; the Escape went out |
| 6 | ceremony | ok | vault f: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [4, 0, 1, 3, 2]; nodes [1, 2] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 6 | backend-outage | ok | node 4's Bitcoin Core killed before T: node 4 latched Lockdown without it and the other four completed the Escape `2c9de525622816bba2f6c8fcd40cf76ce34874f0a5b6f933e0a8386e9ef8e7c3`; node 4 then read: guardian 4 10.77.0.12:7006: serving, LOCKED DOWN, heartbeat 1 s ago, generation claimed, VAULT SCAN FALLBACK, SCAN STALLED: AUTOMATIC ESCAPE UNAVAILABLE, pending 0 |
| 8 | ceremony | ok | vault g: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 4, 3, 1, 0]; nodes [3, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 8 | unrequested-pending | attention-reported | a commitment the journal does not hold (29d49944575bf6fb…, Hold 300 s): a watch run that ended 0.2 s after the reply to the submission raised UNREQUESTED_PENDING_COMMITMENT and ran the hook; freeze under the second PIN locked five guardians down; the Hot never left and the Escape was mined |
| 10 | ceremony | ok | vault h: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 4, 3, 1, 0]; nodes [3, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 10 | clock-step | attention-reported | node 2's clock stepped 900 s ahead: watch raised CHANNEL_FRESHNESS_REJECT_BURST (['guardian 2']); the Hot did not leave early; a Duress spend still locked down 4 guardians; the clock was set back to within 0.09 s of the desk's |
| 11 | ceremony | ok | vault f22-0-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 0, 4, 3, 1]; nodes [1, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-0-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [2, 1, 4, 3, 0]; nodes [1, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-1-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [1, 4, 2, 0, 3]; nodes [0, 3] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-1-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [0, 4, 3, 1, 2]; nodes [0, 3] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-2-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [0, 4, 1, 2, 3]; nodes [0, 2] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-2-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [0, 2, 1, 4, 3]; nodes [0, 2] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-3-duress: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [1, 0, 4, 2, 3]; nodes [0, 1] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | ceremony | ok | vault f22-3-normal: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [0, 1, 2, 4, 3]; nodes [0, 1] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 11 | f22-wire | ok | 4 Normal/Duress pairs across the five VMs: paired serialized PSBT lengths match; guardian-to-guardian bytes equal per link in every pair; round-trip medians 4027.1 and 4059.1 ms, Mann-Whitney p 0.885, KS p 0.534, permutation p 0.754; no PIN in any capture |
| 9 | ceremony | ok | vault r: five guardians drew their keys and PIN slots in memory and endorsed on their own VMs (nodes on VMs [1, 3, 4, 2, 0]; nodes [0, 4] run btc-policy-node-rs), sealed at the desk, btc-policy-verify accepts it; configurations stay on each VM's tmpfs |
| 9 | restart-refused | refused-as-expected | node 2 killed on guardian-4; a new guardian there, a new key, is refused its configuration, the same inode on the VM's tmpfs (exit 123) |
| 9 | reboot-death | fault-demonstrated | guardian-4 rebooted: its tmpfs came back empty, so node 2's configuration is gone, as its key went with its process, and the guardian is dead (ADR-0007); watch raised GUARDIAN_UNREACHABLE_OR_STALE |
| 0 | secret-scan | ok | 644 desk files hold none of the 620 scalars, PINs and credentials of the run |

### Transactions

A public explorer was asked for each transaction on 2027-01-01.

| Drill | Step | Transaction | Block |
| --- | --- | --- | --- |
| 1 | hot-spend | `246bd53bf607b759b0da7f1a11e67b25ed861960b53d57c50cef1157ee8db893` | 337568 |
| 1 | refresh | `1ae33045fab413b6b1b20f4d8299d69aec970a46fd8360871ea6d13dd94419e1` | 337571 |
| 1 | hot-survivors | `83fda46f468aaa006f687488c0174c724d55306e8f6a28991d247fe92ac9427b` | 337572 |
| 7 | one-lost | `54f020e29ecc0e20bdb972eda67473b22a5b3f04021666e7b858c07f1b26d1e3` | 337573 |
| 7 | two-lost | `f7a2b4d565fc9b406edf36a7e6d53e22bdf7d689a15dfb81913d5519fbee7c41` | 337575 |
| 7 | recovery | `af308365770c002dd2b07726bf282cd05a66d485906023c4eba6af234587dc52` | 337578 |
| 2 | standalone-escape | `d55547e6b0a134b569858000071728ae989e0525678dcbbf20d226e7fdb01aba` | 337581 |
| 3 | escape-package | `7fed74b1a1e5685a5258574f6da662d4c0561099d8239cffb1414dc0f3951623` | 337583 |
| 3 | escape-package | `0e37fabc88aea9d84690ff2582b40fbdd71323302a5c128eaf1c7e727d39ca16` | 337583 |
| 4 | netem-one | `f27139395a8811fc4ea77dca7d3266b518888c48c43dfda8359ff50ef6e3d0d5` | 337585 |
| 5 | partition | `8e942bd7423402629c339c60d8f01e4f0934f58a0d0233a47900c1dc12648462` | not on the chain, as required |
| 6 | backend-outage | `2c9de525622816bba2f6c8fcd40cf76ce34874f0a5b6f933e0a8386e9ef8e7c3` | 337592 |

### Measurements

| Drill | Measured | Value |
| --- | --- | --- |
| 1 | Hold start to Hot broadcast and first confirmation | The Hot was absent at 292 checks over 295 s of its 300 s Hold. Exact times were `not measured` |
| 2 | Duress answer to five locked guardians, and `T` to confirmation | `not measured` |
| 3 | Package against the (60, 180] s window, and to confirmation | Taken about 61 s after `T`, confirmed about 1,231 s after `T`, so about 1,170 s after the package |
| 4 | Link shape, and Hold to release | 200 ms delay, 50 ms jitter, 2% loss, on one link and on all five. Release times were `not measured` |
| 5 | The cut and the absence of the Hot | Nodes 3 and 4 cut off. No Hot across 550 s. The count of locked guardians on each side was `not measured` |
| 6 | The outage around `T` | Node 4's Bitcoin Core was down. Node 4 locked down without it, and the Escape confirmed. The time of the outage before `T` was `not measured` |
| 7 | Deaths, spends with losses, Recovery | The alerts reported one lost, two lost and quorum lost. Hot spends confirmed with one and with two guardians lost. Recovery was refused before the lock and confirmed after it |
| 8 | Alert and freeze | The watch run that raised the alert ended 0.2 s after the reply to the submission. The time of the freeze was `not measured` |
| 9 | Restart and reboot | Exit 123. The configuration was gone after the reboot |
| 10 | Clock step | 900 s forward. One freshness alert, four guardians locked down. Time to Lockdown was `not measured` |
| 11 | Pairs, bytes, times, PIN markers | Four pairs, equal PSBT lengths, equal bytes on every link. Median round trips 4,027.1 ms and 4,059.1 ms; Mann-Whitney p = 0.885, Kolmogorov-Smirnov p = 0.534, paired permutation p = 0.754. No PIN marker in the captures |

Four pairs are too few to show that the round trips are equal.

## 3. Alerts

The counts are the lines of the drills' `watch` logs.

| Class | Raised | Cleared | Without a hook entry | Explained by |
| --- | --- | --- | --- | --- |
| `GUARDIAN_UNREACHABLE_OR_STALE` | 7 | 0 | 0 | drills 7 and 9 |
| `PEER_DELIVERY_FAILING` | 10 | 0 | 0 | drill 7 |
| `QUORUM_LOSSES_REDUCED` | 4 | 0 | 0 | drills 7 and 9 |
| `LOCKED_DOWN` | 13 | 0 | 0 | drills 2, 8 and 10 |
| `UNREQUESTED_PENDING_COMMITMENT` | 1 | 0 | 0 | drill 8 |
| `CHANNEL_FRESHNESS_REJECT_BURST` | 1 | 0 | 0 | drill 10 |
| `AUTOMATIC_ESCAPE_UNAVAILABLE` | 5 | 5 | 0 | drill 10. The guardians had just started and were still at their first scan |
| `RECOVERY_PATH_SPEND` | 0 | 0 | 0 | not raised. Monitoring did not run during the Recovery in drill 7 |

Each of the 41 raised alerts has an entry in the hook logs. These are the drills' alerts; section 6 has the soak's.

## 4. Findings

| Priority | Found by | What happened | Status |
| --- | --- | --- | --- |
| P2 | Local rehearsal | Drill 11 stopped before its first spend, because the kit called a helper that had moved | Fixed in `6ead408` before the signet run. A kit test now checks each such name |

The drills on signet found no defect in the programs. The soak found none either. Its kit wrote no plan for the coins left in the vault, because the scan of the coin set ran out of time on the loaded host. That was a defect of the kit (P3). The kit published with this report waits up to an hour for that scan. Another P3 stays: the kit returns no coins before it destroys a vault's keys.

## 5. Teardown

| Check | Result |
| --- | --- |
| Teardown exit status | 0 |
| Pilot VMs running | None |
| Pilot state | Removed after the evidence was copied |
| Coins left | 11,160 sats went back to their lender in `af2774d285ce16fc72ecc003db4c166e5392f3230a30308bb10a76d49c7e2bf8` and `4becdd19f6e6926d65a38dfab2d02249670bd32deec29427f187daeece4ed064`, both in block 337751. The soak's vault keeps 269,904 sats, and the drills' vaults and escape wallets hold nearly all the rest. The kit destroys their keys at the end of each drill, so nobody can spend those coins |
| Secret scan | None of the 620 keys, PINs and credentials of the drills was found in 644 desk files. The scan leaves out the private key folder and the desk backend's data. Section 6 has the soak's |

## 6. One-day soak

A new vault of the same five VMs was sealed after the drills, got three deposits of 100,000 sats and served from 2026-12-31T20:17:44Z to 2027-01-01T20:18:56Z. Each hour a check read every guardian, the operator's status, the chain and the alert log. Every fourth hour it also sent a Hot spend, and at hours 6, 14 and 22 a Refresh, and waited until each was mined. Each Hot spend was looked for about 290 times during the first 295 s of its 300 s Hold, and was not on the network in any of them. A public explorer shows all eight transactions and the three deposits in blocks.

| Field | Value |
| --- | --- |
| Checks | 25, none failed |
| Hot spends | 5, each of 5,000 sats, all mined |
| Refreshes | 3, all mined |
| Alerts | None |
| Guardians up | 5 of 5 at every check |
| Host load over one minute | 12.3 to 62.3 |
| Blocks seen | 337607 to 337748 |
| Wallet ID | `25af99aa20dc200a4684c374b264af6f69e347de899d3644ed59716cafbc140c` |
| Secret scan | 59 files of the soak hold none of its 42 keys, PINs and credentials |

| Hour | Action | Outcome | Transaction | Block |
| --- | --- | --- | --- | --- |
| 0 | health | ok, 5 of 5 guardians, 0 new alerts, load 25.5 |  |  |
| 1 | health | ok, 5 of 5 guardians, 0 new alerts, load 62.3 |  |  |
| 2 | health | ok, 5 of 5 guardians, 0 new alerts, load 23.2 |  |  |
| 3 | health | ok, 5 of 5 guardians, 0 new alerts, load 35.5 |  |  |
| 4 | Hot spend | ok, 5 of 5 guardians, 0 new alerts, load 18.5 | `769c4986f74eb59fd42fee8e3d8dd22fb748172ba445c8ce44fc6fc3b136caf5` | 337625 |
| 5 | health | ok, 5 of 5 guardians, 0 new alerts, load 22.8 |  |  |
| 6 | Refresh | ok, 5 of 5 guardians, 0 new alerts, load 12.3 | `80d895c0ffd30bb5c6e2ae44b5ed3f708b3139a6d67e4a806b8bbe66d937e2c3` | 337633 |
| 7 | health | ok, 5 of 5 guardians, 0 new alerts, load 16.9 |  |  |
| 8 | Hot spend | ok, 5 of 5 guardians, 0 new alerts, load 59.6 | `081b83bf567f896c003588d45318e754203d7ba933c5d4fda10dd625cf21a285` | 337645 |
| 9 | health | ok, 5 of 5 guardians, 0 new alerts, load 25.1 |  |  |
| 10 | health | ok, 5 of 5 guardians, 0 new alerts, load 26.4 |  |  |
| 11 | health | ok, 5 of 5 guardians, 0 new alerts, load 60.4 |  |  |
| 12 | Hot spend | ok, 5 of 5 guardians, 0 new alerts, load 60.4 | `e12124b9ef5078051e9d763278a1b566fe4715a42bebb46f39b0334b933bf600` | 337675 |
| 13 | health | ok, 5 of 5 guardians, 0 new alerts, load 33.4 |  |  |
| 14 | Refresh | ok, 5 of 5 guardians, 0 new alerts, load 26.0 | `921fb50624c4d5e57e9df984e0e86c06b0e0c5cc8eda0c45a43d704bcdea8314` | 337685 |
| 15 | health | ok, 5 of 5 guardians, 0 new alerts, load 40.3 |  |  |
| 16 | Hot spend | ok, 5 of 5 guardians, 0 new alerts, load 30.6 | `8da717fa606a03883350d6b4d1c518aa833626e9353a5c49754ec2ef5b9998e4` | 337699 |
| 17 | health | ok, 5 of 5 guardians, 0 new alerts, load 23.1 |  |  |
| 18 | health | ok, 5 of 5 guardians, 0 new alerts, load 31.2 |  |  |
| 19 | health | ok, 5 of 5 guardians, 0 new alerts, load 34.6 |  |  |
| 20 | Hot spend | ok, 5 of 5 guardians, 0 new alerts, load 27.6 | `3b8e479b40fa96b9d04fbbe0ce86535ce4855765cbe55e5b442191e09c9a89cf` | 337727 |
| 21 | health | ok, 5 of 5 guardians, 0 new alerts, load 37.9 |  |  |
| 22 | Refresh | ok, 5 of 5 guardians, 0 new alerts, load 35.5 | `2229e706b386171d809ef8755cc7014f2d7b81cece7007ab27a18a637d7ea9b1` | 337736 |
| 23 | health | ok, 5 of 5 guardians, 0 new alerts, load 45.3 |  |  |
| 24 | health | ok, 5 of 5 guardians, 0 new alerts, load 56.1 |  |  |

## 7. Limits

- All five VMs shared one host and one virtual network. Separate hosts, sites and operators were not tested.
- The soak covers ordinary Hot spends and Refreshes of one vault, looked at once an hour. It injected no fault and had no Duress and no Recovery.
- A signed spend that never confirms, a stuck Refresh and a clock step across the Hot window were not tested on signet.
- An import of the vault's history that lasts hours was not tested on a public network.
- No hardware signing device took part.
- This is a test with valueless coins. It is not a permission to hold real funds.
