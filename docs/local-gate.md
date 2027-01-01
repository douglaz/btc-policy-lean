# Local gate

`tools/gate.py` is the check a change must pass. The quick gate runs the checks a change
selects, on a two-minute budget. The full gate runs every check, planted control and kernel
replay against one exact commit. The live regtest suites run separately, against the installed
programs.

## Quick gate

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

## Registry

`tools/gate_registry.toml` maps paths to Lake targets, check names, case selectors,
planted controls, and the installed smoke step. Entries use `patterns` for paths,
`targets`, `checks`, `cases` and `controls` for named selections, `smoke = true` to
run the installed executable on the selected cases, and `full` to give a reason to
run the full gate for that entry's selections. Other matching entries still
contribute their quick checks. `optional = true` lets an entry's patterns match nothing
when a source export omits those paths. When a selected entry defers a control to the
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

## Planted controls

Changes to standalone literal `@plant("name")` definitions in the control
factories select those controls and the registry check, including additions
to the corresponding control groups for new definitions. Control removals, changes
to shared or table-driven definitions, and other gate logic changes require the
full gate. Lockfiles, build configuration, the native shim and shared gate
entry points also require the full gate.
The validator
matrix's many scratch rebuild controls also run in the full gate when its main
module changes.

## Full gate

Run the full gate detached against the exact candidate before landing. A failure
blocks the next merge. Pass the candidate commit and a result file. The gate
clones the source with `--no-local` into a new work directory,
checks out the commit detached and enters that clone's pinned shell. The source
defaults to this checkout and the work directory defaults to a fresh directory
under the system temporary directory. The configuration stage reads a file that is not in
memory, so the work directory must be on a disk: the gate refuses a `tmpfs` or `ramfs` one
before it clones. Where the system temporary directory is in memory, name another with
`--work`. Keep its path short: a Unix socket path under it may have at most 107 bytes.

```sh
nix develop --no-update-lock-file --command python3 -I tools/gate.py full \
  --frozen HEAD --source . --result ../full-result.json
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

## Before publishing

The gate runs offline, so it cannot see that the public specification moved. Run
`tools/check-spec-pin.sh` before you push: it fails when the chapters of the specification's
public head differ from the ones at the commit that the records under `conformance/` name. To
publish behind the specification on purpose, write the public head's commit ID on the first
line of `conformance/spec-behind.txt` and the reason below it. The file covers that head only.

Run `python3 tools/check-model-core.py` as well. It compares `S25Core` with the formal model at the
commit that the records name, because the specification's theorems are about the model. Each
definition that differs stands in `conformance/model-differences.txt` with a reason.

## Regtest ceremony and checks

The configuration suite generates a throwaway regtest vault on tmpfs and checks the resulting
TOML files with `node-test`, against PIN slots it builds at the small test cost; the test-only
weak KDF flag keeps these checks fast. A guardian's ceremony without the flag hashes both PIN
slots with three Argon2id passes, 65,536 KiB and four lanes.
`--verify` independently checks the public artifacts with the offline verifier.

From the repository root, enter `nix develop --no-update-lock-file` for the test Python
environment, then run `lake build node-test` before running the configuration checks.

```sh
python3 -I tests/node/ceremony.py EVIDENCE --allow-weak-kdf --verify "$INSTALL/bin/btc-policy-verify"
python3 -I tools/gate.py --node-stage node-config
python3 -I tools/gate.py --node-stage node-kdf-vectors
python3 -I tools/gate.py --node-stage node-key-heap
```

`$INSTALL` is the install folder of the [build recipe](cli-reference.md#build-and-run).
The ceremony writes public evidence to `EVIDENCE`, scans it for its own generated secrets and
removes the temporary configurations at exit. Use `--allow-weak-kdf`, here and on a
guardian, only for throwaway regtest fixtures.

The configuration stage covers the load refusals and the scalar boundaries 0, 1, q − 1, q
and 2²⁵⁶ − 1. The vector stage checks BLAKE2b, Argon2id, the PIN slot vectors and the
published node-key vector from its parent secret, including the three native public keys, and that a
child BIP-32 calls invalid makes the guardian draw again. The key heap stage runs a
guardian ceremony on a known test draw and two known PINs, scans every writable mapping of
the waiting process for the draw, the keys derived from it, both PINs and their Argon2id states,
and checks that it detects a deliberately retained draw. It then scans a whole guardian whose bundle
is out, from a user namespace that may read a hardened process.

The `node-plan` stage runs `tests/node/plan.py`: `spend plan`, `refresh plan`, both `recover` commands, `receive`, `balance` and the three
steps of `rotate` on throwaway vaults against a real Bitcoin Core on regtest, with no guardian. Stand-ins take the requests of
`rotate sweep`. It signs the planned files, lets
Core judge and mine them, and puts a proxy in front of Core for the replies that must refuse a plan. Its cases
run four at a time, each with its own Core, in about 40 seconds.

The `node-hardware` stage runs `tests/node/hardware.py`: the two published vaults for hardware signers are assembled,
endorsed and sealed, then altered one value at a time. The same vaults without the option must give the bytes
in `tests/vectors/ceremony/without-option.json`, which `--write-before` wrote with the programs built before the option existed.
It also gives the validator, the test signer and both submissions files as a device returns them, outputs to addresses
that a device takes for its own included. It takes about ten seconds and needs no backend.

## Live regtest suites

`tests/node/journey.sh` runs the cumulative 3-of-5 regtest journey against the installed
node and verifier. [Cumulative journey](node.md#cumulative-regtest-journey)

`tests/node/chain_sync.sh` holds a scan's reply longer than the quick deadline, mines blocks
meanwhile, drops one connection and lets Core evict the Escape. It then replaces the block that mined
the Escape, and sends a second Escape beside a large mempool with steady arrivals. It takes about a
minute.
[Vault cache](node.md#vault-cache)

`tests/regtest/run.sh` runs the same binaries as a 3-of-5 federation over five Bitcoin Core
regtest backends, with Recovery, crash, outage and partition faults.
[Regtest federation](regtest-federation.md)

`tests/regtest/multihost.sh` runs the same binaries as five nodes and five backends on
separate routable addresses, one network namespace each, over TLS 1.3. It checks who each
route serves, captures the packets between the hosts and checks that none carries plaintext.
[Multi-host regtest](regtest-federation.md#multi-host-regtest)

`tests/regtest/f22.sh` measures paired Normal and Duress runs of the same binaries before `T`.
It compares request and reply lengths and latency on eight surfaces. `F22_TRANSPORT=mtls`,
the default, runs the federation on the multi-host topology over TLS 1.3, and
`F22_TRANSPORT=loopback` runs it over plaintext loopback.
[F22 empirical report](f22-empirical-report.md)

`tests/regtest/drill.sh` runs every flow of the guide with the installed binaries alone: five
guardians in their own network and mount namespaces, a coordinator, an escape wallet and the
cold key holders. It ends with a scan of everything the coordinator holds for every secret of
the run, and writes a drill record. [Operator drill](operator-guide.md#12-the-drill)

`deploy/pilot/` runs the same programs on five guardian VMs under KVM, with no root at any
step: a user-space LAN between them, outbound networking for public signet, and a desk
namespace for the coordinator. Its eleven drills cover spends, Duress, the escape wallet,
link delay and loss, partitions, a backend outage, guardian deaths with cold Recovery, an
unrequested pending spend stopped by `watch` and `freeze`, a rebooted guardian, a stepped
clock and the F22 wire check, on regtest or on public signet with valueless coins.
[Pilot kit](../deploy/pilot/README.md) [Pilot report template](pilot-signet-report.md)

## Coverage records

See [the trust boundary](trust-boundary.md), [the library inventory](libraries.md)
and the conformance records for [ceremony verification](../conformance/offline-ceremony-verifier.yml),
[transaction group validation](../conformance/transaction-group-validator.yml) and
[the revision-5 node](../conformance/minimal-node.yml).
