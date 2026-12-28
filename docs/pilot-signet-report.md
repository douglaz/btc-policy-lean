# Public signet pilot report

This is the template for the report of a pilot run on public signet with five guardian VMs
(`deploy/pilot/`). Copy it, fill every field, and keep the raw drill record beside it. A field
nobody measured says `not measured`; it is never left blank or estimated.

The pilot keeps its cuts: no mainnet, no real funds, valueless signet coins under disposable
keys, no outside users, no web dashboard, and no change to any timing value while the pilot
runs. A drill that fails is reported as failed with its evidence, and a later passing run
under other conditions does not replace it.

## 1. Run

| Field | Value |
| --- | --- |
| Commit | `<full commit ID the binaries were built from>` |
| Binaries | `<sha256 of btc-policy-node, btc-policy-operator, btc-policy-verify from STATE/bin/SHA256SUMS>` |
| Network | signet |
| Start and end (UTC) | `<from the drill record>` |
| Guardian VMs | 5 x `<vCPU>` vCPU, `<MiB>` MiB, NixOS from the pinned nixpkgs |
| PIN slot cost | production Argon2id (no `--allow-weak-kdf`); guardian keys drawn in memory at each ceremony |
| Timing | `hold_secs`, `duress_delay_secs`, `epsilon_secs`, `combine_slack_secs`, `delivery_horizon_secs` as sealed |
| Recovery lock | `0x00400000 \| 4`: 2,048 s |
| Funding | `<signet sats deposited per vault, and from which faucet>` |

## 2. Drills

`deploy/pilot/drills.py --record FILE --report FILE.md` writes the table below from the
record. Paste it whole. The outcome of each step is `ok`, `refused-as-expected`,
`attention-reported`, `fault-demonstrated` or `FAILED`.

| Drill | Step | Outcome | Detail |
| --- | --- | --- | --- |
| | | | |

Per drill, state what the table does not:

| Drill | Measured | Value |
| --- | --- | --- |
| 1 | Hold start to Hot broadcast, and to its first confirmation | |
| 2 | Duress answer to Lockdown on all five; T to the Escape's first confirmation | |
| 3 | Seconds after T at which the escape wallet took the parent, against `(T + delivery_horizon, T + combine_slack]`; package to confirmation | |
| 4 | The netem shape on one link and on all five; Hold to release under each | |
| 5 | The cut; the Hot's absence across the window; guardians locked down on each side | |
| 6 | The outage around T; the latch on the guardian without a backend; the Escape's confirmation | |
| 7 | The `watch` line for each death; the spend at one and at two lost; Recovery confirmation after the lock | |
| 8 | Seconds from the submission's reply to the end of the `watch` run that raised `UNREQUESTED_PENDING_COMMITMENT`; seconds to the freeze | |
| 9 | Exit status of a new guardian's start on the dead one's configuration; what `/guardian` held after the reboot | |
| 10 | The clock step; the burst `watch` reported; seconds to Lockdown | |
| 11 | Pairs; serialized PSBT lengths; byte differences per link; round-trip medians and p-values; PIN markers found on the wire | |

## 3. Alerts

Every line `btc-policy-operator watch` wrote during the run, counted by class and state, and
each raised alert matched to the drill that caused it. An alert no drill explains is an
incident: file it.

| Class | Raised | Cleared | Hook failures | Explained by |
| --- | --- | --- | --- | --- |
| `GUARDIAN_UNREACHABLE_OR_STALE` | | | | |
| `QUORUM_LOSSES_REDUCED` | | | | |
| `LOCKED_DOWN` | | | | |
| `RECOVERY_PATH_SPEND` | | | | |
| `CHANNEL_FRESHNESS_REJECT_BURST` | | | | |
| `UNREQUESTED_PENDING_COMMITMENT` | | | | |

## 4. Findings

One row per defect found, with its tracker id and priority (P0 to P3). A P0 or P1 stays open
with its evidence until it is fixed and the drill that showed it passes on the fixed commit.

| Id | Priority | Drill | What happened | Status |
| --- | --- | --- | --- | --- |
| | | | | |

## 5. Teardown

| Check | Result |
| --- | --- |
| `deploy/pilot/down.sh` exit status | |
| QEMU processes of the pilot left running | |
| State folder removed (`--purge`) | |
| Secret scan of the desk folders (`secret-scan` step) | |
