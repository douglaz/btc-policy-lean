# Signet pilot kit: five guardian VMs with no root

This folder boots the five guardians of a pilot vault as five small KVM virtual machines on
one Linux host, runs the eleven pilot drills against them, and stops everything again. No
step uses `sudo`, a root-owned bridge or a tap device of the host. The pilot spends valueless
signet coins under disposable keys; it never touches mainnet.

| File | What it does |
| --- | --- |
| `vm.nix` | The NixOS guardian VMs and the host tools, from the nixpkgs revision `flake.lock` pins |
| `up.sh` | Builds the VMs, starts the LAN switch, boots the five VMs and the desk namespace, waits for SSH |
| `status.sh` | One line per part of the pilot; exits 0 only when every part is up |
| `down.sh` | Stops every part by its PID file and monitor socket and clears the locks; `--purge` removes the state folder |
| `ssh.sh` | A root shell or command on one VM, over the run's disposable key |
| `desk.sh` | A command inside the desk namespace, the coordinator's place on the pilot LAN |
| `drills.py` | The eleven drills, run from the desk |
| `f22_pilot.py` | Drill 11: paired Normal and Duress timing and bytes across the VMs, and the wire scan for PINs |
| `soak.py` | The Survivor soak: one vault whose guardians, Bitcoin Core and `watch` keep running, with checkpoints |

## What it needs

An x86-64 Linux host with Nix, `/dev/kvm` readable and writable by the user, unprivileged
user namespaces, `/dev/net/tun` open to the user and about 8 GiB of free memory. The state
folder needs a few GiB on regtest. For public signet, budget space for six copies of the chain
and its transaction index, five for the VMs and one for the desk. Every program comes from the Nix store.

## Layout

```text
              host loopback                     pilot LAN (vde_switch, user-space)
   127.0.0.1:SSH_BASE+i ──wan0── guardian-i ──lan0── 10.77.0.1i   i = 0..4
                                                 └── 10.77.0.2   desk namespace
```

- **lan0** joins the five VMs and the desk on a `vde_switch` the user runs. It carries the
  guardians' TLS 1.3 channel, their Bitcoin Core peering, and the desk's reads and requests.
  The drills shape it with `tc netem`, cut it with `nft` and capture it at the desk.
- **wan0** is QEMU user networking: outbound TCP for public signet peers, and SSH from the
  host's loopback with the disposable key `up.sh` made.
- **The desk** is a user and network namespace whose tap device is plugged into the switch at
  10.77.0.2. The coordinator key, the journal, `watch` and its hook, the escape wallet and the
  desk's own Bitcoin Core run there.

Each VM has 1 vCPU and 1,536 MiB by default (`--memory`, at most 2,048; `--cores 2`), so five
take 7.5 GiB. It mounts the host's `/nix/store` read-only over 9p, the binaries from the state
folder read-only, and keeps a qcow2 root for Bitcoin Core: 4 GiB by default, `--disk MIB` up
to 65,536. The image is thin, so the host pays only for what the VM writes. Use `--disk 49152`
for public signet with its transaction index. A disk kept across
`down.sh` keeps its size: `up.sh` refuses another `--disk` until `down.sh --purge`. The pilot’s process evidence
lives on `/guardian`, a tmpfs, and its key and PIN slots in the guardian process alone: a
reboot wipes both, which is how the drills show that a guardian whose VM restarts is dead
(ADR-0007).

## Run it

```sh
nix develop --no-update-lock-file --command lake build btc-policy-node btc-policy-operator btc-policy-verify
STATE=$HOME/.local/state/btc-policy-pilot
deploy/pilot/up.sh --state-dir "$STATE"
nix develop --no-update-lock-file --command deploy/pilot/desk.sh --state-dir "$STATE" \
    python3 -I deploy/pilot/drills.py --state-dir "$STATE" --network regtest --drills smoke \
    --record "$HOME/pilot-record.json" --report "$HOME/pilot-report.md"
deploy/pilot/down.sh --state-dir "$STATE" --purge
```

### Mixed Rust and pure-Lean guardians

Without the two options below every guardian is pure Lean. `up.sh --rust-bin DIR` also copies a
built `btc-policy-node-rs` into the state folder, with `btc-policy-operator-rs` and
`btc-policy-verify-rs` when `DIR` has them, and lists them in `STATE/bin/SHA256SUMS`. Then
`--rust-members 0,1`, on `drills.py` or `soak.py init`, runs `btc-policy-node-rs --v2` on the VMs
it names, 0 to 4; the desk's programs stay pure Lean. The record and the report name each VM's
guardian program and the SHA-256 of every program the run used.

```sh
deploy/pilot/up.sh --state-dir "$STATE" --rust-bin ../btc-policy-rust/target/release
nix develop --no-update-lock-file --command deploy/pilot/desk.sh --state-dir "$STATE" \
    python3 -I deploy/pilot/drills.py --state-dir "$STATE" --network regtest --drills smoke \
    --rust-members 0,1 --record "$HOME/pilot-record.json" --report "$HOME/pilot-report.md"
```

The Rust guardian of commit `85b9041` keeps a descriptor wallet; the one of `6206dd1` does not, and `status` shows it as `VAULT SCAN FALLBACK` and
ends with `status: ATTENTION`. The drills and the soak accept that one complaint, from the Rust guardians only.

Build the Rust programs on this host in their own repository's `nix develop`: the VMs load their
libraries from the host's `/nix/store`.

### State and networks

The state folder must be outside any git checkout. It holds the VM disks, the SSH key, the
sockets and PID files, a copy of the binaries with their `SHA256SUMS`, and the desk's folders;
the guardian secrets stay inside the VMs. `up.sh` refuses to start over a state folder whose
pilot is still up.

`--network regtest` runs every drill deterministically: the desk mines and steps time.
`--network signet` runs the same drills on public signet. There the guardians' Bitcoin Core
instances reach signet peers over wan0, peer with each other on lan0, and let LAN peers fetch
blocks during their initial download; the desk has no public peers and dials all five
guardians, so it syncs from whichever is ahead. Each guardian's Bitcoin Core keeps its
transaction index with a 256 MiB database cache, a 100 MB mempool and 16 connections, so it
fits a 1,536 MiB VM. The drills wait for blocks and for the 2,048-second Recovery lock, and use
production Argon2id.

While the six instances sync, the run logs each one's height, verification progress, index
state, peers and free disk every minute. A Bitcoin Core that exits stops the run at once with
the end of its `debug.log`, and so does a sync that gains no block in 30 minutes. A first sync
of public signet takes hours.

Every amount a drill moves is a share of `--unit-sats`: a vault gets one or two units, a Hot
spend moves a tenth or three tenths of one. The unit is 100,000,000 sats on regtest and
100,000 on signet, the smallest that keeps every fee over the relay floor and every Escape over
the 95 % coverage. The plans choose their own fees. A Recovery pays 10,000 sats, or a twentieth
of the unit where that is less. Drill 3 puts less than its share into its vault: a coin so small
that an Escape at the relay rate would take over 5 % of it. The planned Escape then pays the sealed
1 sat/vB floor and leaves the rest to a child, and the drill checks its fee on the mined transaction.

| Drills on signet at 100,000 sats | Into vaults | With the wallet's fees |
| --- | --- | --- |
| all eleven | 0.0195 sBTC | 0.0199 sBTC |
| `smoke` (1, 4, 5, 8, 9) | 0.0065 sBTC | 0.00664 sBTC |
| one of 2, 3, 6 or 8 | 0.001 sBTC | 0.00102 sBTC |
| 11 (four pairs) | 0.008 sBTC | 0.00816 sBTC |

The first signet run creates the desk wallet `pilot`. `--sync-only` starts and syncs the six
instances, opens the wallet, prints its funding address, its balance and what the selected
`--drills` need, and stops without a drill (`--record` is then optional). A run whose wallet
holds less than its drills need prints the same and exits 3 before the first drill. Fund the
address with valueless signet coins, wait for a confirmation and repeat the command with the
same state folder. `STATE/desk/signet-core` holds the wallet and the chain between runs,
including across `down.sh` without `--purge`.

A run ends by returning its coins to that wallet, while the keys still exist: what the escape
and Hot wallets hold at once, then each vault by two cold keys, once its 2,048 s lock has
passed. On signet that adds about an hour. The step `coins-returned` names the transactions,
and each wallet or vault that failed. A failure there does not change the drills' result.

```sh
deploy/pilot/up.sh --state-dir "$STATE" --disk 32768
nix develop --no-update-lock-file --command deploy/pilot/desk.sh --state-dir "$STATE" \
    python3 -I deploy/pilot/drills.py --state-dir "$STATE" --network signet --sync-only
```

`--drills` takes a comma-separated list or `smoke` (1, 4, 5, 8 and 9). Each drill seals its own
vault; drill 9 reboots a VM and always runs last. The record is JSON, one row per step with
its drill, outcome and detail; `--report` writes the same rows as the markdown table of
`docs/pilot-signet-report.md`.

| Drill | What it shows |
| --- | --- |
| 1 | Hot spend and Refresh; a Hot whose accepting guardian dies in Hold is released by the four survivors |
| 2 | Duress PIN: the Normal answer, Lockdown on every guardian, the standalone Escape |
| 3 | A below-floor Escape paid for by `escape-wallet serve` over TLS 1.3 inside its export window |
| 4 | `tc netem` delay and loss on one link, then on all five: no early release, no missed Lockdown |
| 5 | Two guardians cut off by `nft` during Duress while a Hot is in Hold: no Hot broadcast |
| 6 | One guardian's Bitcoin Core down across T: it latches, the other four complete the Escape |
| 7 | One, two and three guardians dead: `watch` alerts each, spends succeed at one and two lost, cold Recovery after the lock |
| 8 | A pending spend the journal does not hold: `watch` alerts in Hold, `freeze` stops it |
| 9 | A guardian VM rebooted: a replacement guardian draws a new key and refuses to endorse the lost member’s configuration |
| 10 | One guardian's clock stepped: freshness rejects, a `watch` burst alert, no early release, Lockdown lands |
| 11 | Equal serialized PSBT lengths and TCP payload bytes per link, and a PIN-marker scan of the captures. Timing only with `F22_PILOT_PAIRS=30` or more |

Each step of the record and each checkpoint of the soak carries the host's load averages, because a
loaded host stretches every time it measures. When the bytes of a pair differ, drill 11 names the
links that opened more than one connection in each arm.

Drill 11's default four pairs exercise the capture and byte comparisons. They cannot test the
timing: with so few, no gap of any size is improbable enough to fail the check, so the record says
`timing NOT TESTED` and only gives the medians. With `--rust-members` the second arm of a pair
redraws its keys until each node runs the same guardian program as in the first, about ten draws a
pair with two Rust members, because the two programs frame their messages in different lengths. For
the timing, set `F22_PILOT_PAIRS=30` or run the 32-pair mTLS audit in `tests/regtest/f22.sh`.

## The Survivor soak

`soak.py` keeps one vault alive for the length of a soak, 14 days on signet, and records
checkpoints against it. Its guardians, the six Bitcoin Core instances and `watch` keep running
between commands, inside the VMs and the desk namespace.

```sh
soak() { nix develop --no-update-lock-file --command deploy/pilot/desk.sh --state-dir "$STATE" \
    python3 -I deploy/pilot/soak.py "$@" --state-dir "$STATE"; }
soak init --network signet          # set up the vault, fund it with three units and start the watch
soak check                          # a checkpoint: guardians, status, alerts, chain
soak check --spend                  # the same, with one Hot spend waited for until mined
soak check --refresh                # the same, with one Refresh
soak status                         # age, checkpoints, alerts and what runs
soak stop                           # the retirement plan, the coins back, then stop everything the soak started
```

`init` takes `--unit-sats` and `--name` (default `survivor`) and needs three units plus fees
in the desk wallet on signet. It sets up the vault through the coordinator over TLS to the five
VMs. Each guardian draws its key, endorses, receives the PINs during preparation over TLS
and serves in the same process. Its host credentials and one-time pairing code travel through
pipes. The guardian outlives the SSH session that started it. `watch` polls every 30 seconds with its log and
alert hook.

`check` fails, exits 1 and records `FAILED` when a guardian process, a Bitcoin Core or `watch`
has stopped, when `status` reports anything but that scan fallback, when the backends are not
at one tip, or when `watch` has raised any alert since the previous checkpoint; the record keeps
the total since `init` too. `--spend` sends a twentieth of a unit to the Hot address and waits
through its Hold until it is mined; `--refresh` consolidates the vault's coins once they are old enough.
With both, the Refresh goes first. Each command appends a JSON line to
`STATE/soak/log.jsonl` and rewrites `STATE/soak/report.md`. `stop` writes the retirement plan
for what the vault holds to `STATE/soak/retire.json`, returns the vault's coins to the desk wallet
by two cold keys once their lock has passed (about an hour on signet), then ends `watch`, the guardians and the
six instances, scans `STATE/soak` for the soak's scalars, PINs and credentials, and marks the soak
stopped. The scan leaves out what the drills' scan does; if it finds a secret, `stop` records
`FAILED` and exits 1. A soak that an earlier kit started, or whose `init` failed before the vault was
sealed, has no record of its secrets: `stop` ends it, scans nothing, records `NOT SCANNED` and exits 1.
`drills.py` refuses to run while a soak serves.

The temporary test key files and Core RPC credentials live on tmpfs in
`/dev/shm` on the desk and on the guardians' own tmpfs. Use a host with RAM-backed swap or
swap disabled. A restart of a guardian loses its signing key, and a host reboot loses the
soak's operator keys. `check` reports the failure in the checkpoint. `stop` releases the
temporary keys once it has stopped every process. The desk's signet chain and its separate
funding wallet persist between runs. Keep the soak record before `down.sh --purge`.

## Stop it

`down.sh` asks each QEMU to quit on its monitor socket, then signals only a process whose PID
file and recorded start time identify a live process running the expected program. It stops
what the drills recorded under `desk/pids`, then the desk namespace and the
switch, and removes the sockets and `up.lock`. `--purge` then removes the state folder.
