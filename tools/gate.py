"""Build and check the offline tools inside their development shell."""

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from datetime import datetime, timezone
import difflib
import filecmp
from fnmatch import fnmatchcase
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import stat
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory, gettempdir, mkdtemp
from threading import Lock, Thread
import time
import tomllib

ROOT = Path(__file__).resolve().parents[1]
NIXPKGS_REV = "aff8a0b28396750446e5537a96461bc4facdb287"
NIXPKGS_LEAN_REV = "08188e72276848880a783b2a36619fe3766f3173"
BIPS_REV = "0eb2775bd8fffe05fabc61a6a263db0f9f503a1a"
WYCHEPROOF_REV = "c0cfeee0654850a5f407628a00381e6e685227cd"
WALK = ("lake", "env", "lean", "tools/Walk.lean")
REGISTRY = Path("tools/gate_registry.toml")
S25_ROOTS = ("S25Core", "S25Proofs", "S25Exhibits")
REGISTRY_CONTROLS = {"registry-unmapped-file", "registry-empty-pattern", "registry-unmapped-control",
                     "registry-unmapped-plant", "registry-unknown-function", "registry-function-mismatch",
                     "registry-s25-skips-full-gate", "quick-deadline-unreachable", "quick-measure-orphans"}
BUILD_TARGETS = ("Verifier", "btc-policy-verify", "derivationVectors", "vectors", "secpVectors",
                 "readerCases", "validatorCases", "Node", "btc-policy-node", "node-test",
                 "btc-policy-operator")
NODE_CONTROLS = {
    "backend-order", "backend-redirect", "backend-rounding", "backend-txid", "backend-wallet-timeout",
    "ceremony-evidence-copy", "ceremony-pins-unwiped",
    "setup-header-unlocked", "setup-header-unwiped", "setup-operator-pin-unlocked", "locked-buffer-dumped", "setup-guardian-pin-unlocked", "guardian-signing-copy-unlocked", "ceremony-weak-cost-silent", "config-double-match-normal",
    "endorse-credential-accepted",
    "start-with-other-unsealed-values",
    "events-wait-on-sign-lock", "pin-slots-unlocked", "reply-unknown-member-refused", "wallet-probe-reported-serving",
    "wallet-down-reports-serving",
    "long-operation-deadline", "long-operation-window-fixed", "operator-unanswered-refuses", "operator-walk-root-unchecked",
    "operator-walk-unlinked", "s25-watch-pass-unbounded", "vault-escape-reads-behind-tip", "vault-older-scan-replaces",
    "wallet-hidden-coin-served", "wallet-locked-coin-served", "submit-takes-another-commitment",
    "submit-warning-unchecked", "submit-record-after-offer", "submit-delivery-forgotten", "submit-watch-takes-any-output",
    "submit-unconfirmed", "submit-pin-kept-in-watch", "submit-body-unwiped", "submit-lost-report-ignored",
    "submit-saved-replaced", "refresh-batch-after-unobserved", "freeze-draws-expiry", "block-reply-uncut", "watch-lost-block-kept", "watch-returned-fork-kept", "watch-range-checked-first",
    "operator-reply-end-unread", "thread-shortage-fatal",
    "deadline-takes-task-lock", "deadline-stop-from-promise",
    "vault-repair-moves-cache", "vault-scan-needs-its-tip", "wallet-checkpoint-unrecorded", "wallet-import-first-tip", "wallet-range-unbounded",
    "wipe-constant-admitted", "wipe-constant-unseen",
    "config-accepts-revision-four", "config-operator-horizon", "config-operator-mainnet", "config-zero-duress-delay",
    "config-default-combine-slack", "config-retired-pin-table", "config-pin-first-match-returns",
    "config-pin-role-unchecked", "config-short-combine-slack",
    "config-pin-input-unwiped", "config-argon2-output-unwiped", "config-tagged-output-unwiped",
    "connection-cap-exceeded", "decode-wipe-in-verifier", "envelope-digest-joined", "envelope-fields-unwiped",
    "envelope-sender-unbound", "health-peers-any-give-up",
    "guardian-clone-accepted", "guardian-parent-outlives-bundle", "guardian-wrong-child", "key-draw-unwiped", "key-load-shared", "key-scalar-reduced", "lifecycle-outer-poison", "lifecycle-shed-pin",
    "node-handle-alias", "node-handle-inductive", "node-linked-hook", "node-panic-accessor", "node-reached-hook", "node-walk-core-override", "operator-panic-accessor",
    "node-mainnet-without-pilot", "node-mainnet-with-test-override", "operator-test-signer-signs-mainnet", "escape-wallet-admits-unbound",
    "escape-child-fee-unbounded", "escape-package-floor-unread", "escape-package-feerate-bounded",
    "escape-relay-floor-unread", "escape-credential-unlocked",
    "escape-package-weight-unbounded", "escape-child-kept-too-cheap", "escape-child-size-fixed",
    "sign-pin-bound-widened", "ceremony-shared-parent-admitted", "ceremony-read-auth-not-boolean", "ceremony-budget-ignored",
    "assembly-before-confirmation", "short-lock-takes-fixed-word",
    "option-half-given", "option-hot-fingerprint-admitted", "option-ancestors-uncompared",
    "policy-keys-uncompared", "policy-text-uncompared", "policy-unread-offline", "policy-unlisted-offline",
    "global-key-taken", "finalized-input-taken", "challenge-names-other-keys", "derivation-sent-on",
    "plan-output-unlabelled", "plan-policy-unchecked",
    "freeze-needs-cookie", "cookie-link-followed", "cookie-shared-admitted", "cookie-limit-widened", "cookie-head-unwiped",
    "test-sign-group-unchecked", "watch-hook-inherits-streams", "watch-hook-killed-unchecked", "backup-retired-member-admitted",
    "plan-null-ignored", "plan-close-skipped", "plan-mempool-unread", "plan-network-unchecked", "plan-rows-unbounded",
    "plan-parent-unsigned", "plan-recovery-as-parent", "plan-second-parent-ignored", "plan-change-confirmed",
    "plan-child-on-mainnet",
    "plan-change-optional", "plan-floor-without-left-out", "plan-floor-without-immature", "plan-preview-unchecked",
    "refresh-age-without-margin", "refresh-aside-over-cap", "refresh-aside-parents-counted", "refresh-old-coin-silent",
    "plan-write-unflushed", "plan-write-left", "operator-reply-end-awaited", "sign-reply-at-length",
    "recovery-immature-composed", "recovery-previous-unread", "recovery-own-transaction-unread", "recovery-offer-unchecked",
    "recovery-parents-unbounded", "recovery-address-unproved",
    "receive-mark-unread", "receive-network-unread", "balance-young-left-out", "balance-lock-from-own-block",
    "rotate-unseen-coin-counts", "rotate-escape-named-unshown", "rotate-cut-means-absent", "rotate-blocks-unread",
    "rotate-waiting-sweep-ends", "rotate-first-pin-ends", "rotate-futile-later", "rotate-sweep-unrecorded",
    "rotate-late-deposit-unnamed", "rotate-one-file-taken", "rotate-missing-journal-taken", "rotate-lock-released",
    "rotate-watch-file-left", "rotate-ends-without-next", "rotate-record-named-as-watch", "rotate-record-in-sweep",
    "rotate-needs-no-next", "rotate-needs-a-sweep", "rotate-unproved-end-succeeds", "rotate-absent-file-deleted",
    "operator-report-unflushed", "escape-last-line-unflushed", "escape-refusal-tells-number",
    "status-catching-up-accepted", "status-window-per-guardian", "status-recheck-ages-heartbeats", "status-journal-before-answers",
    "status-prints-history-number", "status-repeats-peer-text", "watch-repeats-peer-text", "watch-escape-unavailable-omitted",
    "watch-recovery-explained", "watch-last-words-lost", "watch-dropped-reject-read-as-none", "watch-gap-untold", "watch-consumed-before-line", "watch-file-holds-text",
    "status-count-unbounded", "watch-counts-foreign", "watch-second-foreign-silent", "pending-prints-foreign-id",
    "record-missing-reads-empty", "status-age-unbounded", "pending-names-unbounded", "submit-node-wraps",
    "receive-chunk-unwiped",
    "read-member-certificate", "read-unauthenticated",
    "live-relay-unsent", "live-spend-refused",
    "receive-head-unwiped", "receive-moved-unwiped", "relay-un-stretched-identity",
    "revision-five-relay-compared-after-wipe",
    "s25-canonical-relay-boxed", "s25-carrier-ignores-ruling-owner", "s25-channel-envelope-unwiped",
    "s25-channel-poison-precedence", "s25-detached-permit-leak", "s25-escape-pre-witness-ignores-generation",
    "s25-export-any-rejection", "s25-export-ignores-session", "s25-export-pre-horizon",
    "s25-handoff-skips-recheck", "s25-handoff-unlinked-rpc", "s25-lineage-ignores-edge-cap", "s25-lineage-walks-after-stop",
    "s25-link-unregisters-before-response", "s25-operator-contacted-early",
    "s25-operator-proof-unchecked", "s25-operator-receipt-unchecked", "s25-partial-dispatch-outside-fence",
    "s25-partial-envelope-unwiped", "s25-partial-first-endpoint-only", "s25-partial-ignores-journal-fault",
    "s25-partial-ignores-outbox-cap", "s25-partial-ignores-retry-interval", "s25-partial-send-past-deadline",
    "s25-partial-inner-unwiped", "s25-partial-payload-boxed", "s25-partial-poison-unordered",
    "s25-partial-retry-ignores-deadline", "s25-partial-signature-hex-boxed",
    "s25-partial-signature-hex-unwiped", "s25-partial-txid-before-expiry", "s25-poison-sever-keeps-queue",
    "s25-poison-skips-sever", "s25-relay-outside-fence", "s25-relay-drops-busy-peer",
    "s25-relay-drops-unreachable", "s25-relay-ignores-reply-deadline",
    "s25-relay-ignores-retry-interval", "s25-relay-retry-skips-expiry", "s25-relay-resend-unwiped",
    "s25-relay-delays-unreached-peer", "s25-relay-worker-per-carrier",
    "s25-carrier-answers-during-ruling", "s25-backoff-before-relay", "s25-backoff-uncapped", "s25-unrelayed-carrier-waits",
    "refresh-held-by-arm", "compact-size-longer",
    "s25-carrier-holds-every-copy", "s25-relay-unmarked-at-first-write",
    "s25-poison-unfreezes-heartbeat", "s25-native-heartbeat-bucket",
    "s25-settlement-unmarks-terminal",
    "coordinator-signature-unverified", "signature-bound-widened", "signature-bound-reads-user", "pin-budget-correct-resets", "pin-budget-forgets-failures",
    "s25-settlement-needs-proposal", "s25-settlement-unbounded", "s25-sign-pin-unwiped",
    "s25-history-one-pin", "s25-history-counts-index", "s25-tick-skips-volatile-latch",
    "s25-watch-active-stepback", "s25-watch-unlinked-range", "s25-watched-counts-mempool-spends",
    "s25-watched-omits-authorized-outputs", "sign-body-unbounded", "signature-hex-boxed", "surfaces-health-arm",
    "surfaces-pending-queue", "tls-arrival-unpinned", "tls-ber-default-admitted",
    "tls-ber-header-admitted", "tls-binding-unverified", "tls-drop-skipped",
    "tls-shared-binding-tag", "share-after-handshake", "header-deadline-after-handshake", "share-name-kept-from-startup",
    "independence-cosigners-uncompared", "independence-parity-compared",
    "escape-wallet-else-ignored", "escape-wallet-lock-plain", "escape-wallet-guardian-skips",
    "artifact-limit-widened", "backup-index-any-name", "backup-index-open", "ceremony-file-mode-from-umask",
    "escape-proof-any-signers", "escape-proof-one-signer", "escape-proof-any-transaction", "left-out-wait-is-one-hour", "short-hold-unasked",
    "config-backend-host-name", "config-size-unbounded", "independence-record-unwritten", "query-ignored-everywhere",
    "read-body-bounded", "recovery-reads-live-limits", "recovery-refuses-repeated-channel", "request-finalized-input-admitted",
    "request-witness-script-unmatched", "template-local-values-unchecked", "template-operator-unpinned",
    "template-spelling-unchecked", "tls-date-day-unchecked", "tls-second-certificate-admitted",
}
# Quick stops itself this long after tools/gate.sh starts, which leaves the launcher's own
# 117-second limit room for the report, the workers' exit and the scratch cleanup.
QUICK_SECONDS = 108
COMPARISON_GIT_ENV = ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE")
class GateError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise GateError(message)


def command(args, root, capture=False, extra_env=None, *, merge_stderr=True):
    if args[:2] == ("lake", "build") and root != ROOT:
        # The scratch tree contains intentional source edits and copied Lake traces.
        args = ("lake", "--rehash", *args[1:])
    print(f"+ {' '.join(str(arg) for arg in args)}", flush=True)
    start = time.monotonic()
    environment = os.environ.copy()
    # Comparison metadata belongs to this checkout. Lake also invokes Git in its dependencies.
    for variable in COMPARISON_GIT_ENV:
        environment.pop(variable, None)
    if extra_env:
        environment.update(extra_env)
    if capture:
        result = subprocess.run(args, cwd=root, text=True, env=environment, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT if merge_stderr else None)
        wiped = False
    else:
        result, wiped = run_watched(args, root, environment)
    print(f"  exit {result.returncode} in {time.monotonic() - start:.3f}s", flush=True)
    result.check_returncode()
    require(not wiped, CONSTANT_WIPE)
    return result.stdout


# What c/node.c prints where it leaves a wipe out. The programs that print it go on, so the gate refuses it.
CONSTANT_WIPE = "a wipe reached a constant of the program"


def run_watched(args, root, environment):
    """Runs a check with its standard error passed on line by line, and says whether CONSTANT_WIPE was in it."""
    seen = []

    def forward(stream):
        for line in stream:
            sys.stderr.write(line)
            sys.stderr.flush()
            if CONSTANT_WIPE in line:
                seen.append(line)

    child = subprocess.Popen(args, cwd=root, text=True, errors="replace", env=environment, stderr=subprocess.PIPE)
    reader = Thread(target=forward, args=(child.stderr,), daemon=True)
    reader.start()
    try:
        code = child.wait()
    except BaseException:
        child.kill()
        child.wait()
        raise
    reader.join(5)  # A program left behind can hold the stream open.
    return subprocess.CompletedProcess(args, code), bool(seen)


@contextmanager
def stage(name):
    start = time.monotonic()
    print(f"{name}: start", flush=True)
    try:
        yield
    except BaseException:
        print(f"{name}: FAIL in {time.monotonic() - start:.3f}s", flush=True)
        raise
    else:
        print(f"{name}: PASS in {time.monotonic() - start:.3f}s", flush=True)


def lockfiles(root):
    alternate = root / "lakefile.lean"
    require(not alternate.exists() and not alternate.is_symlink(), "alternate Lake configuration is forbidden")
    config = tomllib.loads((root / "lakefile.toml").read_text())
    manifest = json.loads((root / "lake-manifest.json").read_text())
    overrides = root / ".lake/package-overrides.json"
    require(not overrides.exists() and not overrides.is_symlink(), "Lake package overrides are forbidden")
    require(config["require"] == [{"name": "secp-shim", "path": "c"},
                                  {"name": "btc-codec-lean", "path": "packages/btc-codec-lean"}], "Lake dependency declaration drift")
    require(config.get("packagesDir", ".lake/packages") == manifest["packagesDir"] == ".lake/packages",
            "Lake packages directory drift")
    require(manifest["lakeDir"] == ".lake"
            and manifest["name"].strip("«»") == config["name"]
            and manifest["fixedToolchain"] is False, "Lake workspace lock drift")
    require(len(manifest["packages"]) == 2, "Lake dependency count drift")
    entries = {entry["name"].strip("«»"): entry | {"name": entry["name"].strip("«»")}
               for entry in manifest["packages"]}
    require(entries.get("btc-codec-lean") == {
        "name": "btc-codec-lean", "dir": "packages/btc-codec-lean", "type": "path", "scope": "", "inherited": False,
        "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json",
    }, "Lake codec configuration drift")
    require(entries.get("secp-shim") == {
        "name": "secp-shim", "dir": "c", "type": "path", "scope": "", "inherited": False,
        "configFile": "lakefile.lean", "manifestFile": "lake-manifest.json",
    }, "Lake shim configuration drift")
    require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1",
            "Lean toolchain drift")
    require("version 4.37.1" in command(("lean", "--version"), root, capture=True),
            "Lean 4.37.1 is required")
    nix_locks(root)


def nix_locks(root):
    lock = json.loads((root / "flake.lock").read_text())
    bips_url = "https://github.com/bitcoin/bips.git"
    bips_ref = "refs/heads/master"
    repos = {
        "nixpkgs": ("NixOS", "nixpkgs", NIXPKGS_REV),
        "nixpkgs-lean": ("NixOS", "nixpkgs", NIXPKGS_LEAN_REV),
        "wycheproof": ("C2SP", "wycheproof", WYCHEPROOF_REV),
    }
    names = ("nixpkgs", "nixpkgs-lean", "bips", "wycheproof")
    nodes = lock["nodes"]
    require(lock["root"] == "root" and lock["version"] == 7
            and set(nodes) == {"root", *names}
            and nodes["root"] == {"inputs": {name: name for name in names}},
            "Nix dependency count drift")
    declared = json.loads(command(("nix", "eval", "--impure", "--json", "--expr",
                                   "(import ./flake.nix).inputs"), root, capture=True))
    require(set(declared) == set(names), "Nix input declaration drift")
    originals = {"bips": {"type": "git", "url": bips_url, "ref": bips_ref, "rev": BIPS_REV}}
    urls = {"bips": f"git+{bips_url}?ref={bips_ref}&rev={BIPS_REV}"}
    for name, (owner, repo, rev) in repos.items():
        originals[name] = {"type": "github", "owner": owner, "repo": repo, "rev": rev}
        urls[name] = f"github:{owner}/{repo}/{rev}"
    metadata = {
        "nixpkgs": {"lastModified": 1789073787,
                    "narHash": "sha256-xfX/toC2QV707s06GbP4II/TxYF0fNQj7s5/LClNDKc="},
        "nixpkgs-lean": {"lastModified": 1798271609,
                         "narHash": "sha256-RyqXT19cGiIB62mtaHsO+FqelbvC+LbF0q211xQyCxY="},
        "bips": {"lastModified": 1796674953, "revCount": 5029,
                 "narHash": "sha256-0325ZyNWXljxhY2nx8S9HrwqdfO7Wrsk4M4La1WTvH8="},
        "wycheproof": {"lastModified": 1795979841,
                       "narHash": "sha256-DW/OkqbHOC3OAcebhZHP0EFDvhO8C5adSnNLrb1f6tw="},
    }
    for name in names:
        flag = {} if name.startswith("nixpkgs") else {"flake": False}
        require(declared[name] == ({"url": urls[name]} | flag), f"{name} revision drift")
        require(nodes[name] == ({"original": originals[name],
                                 "locked": originals[name] | metadata[name]} | flag),
                f"Nix dependency lock drift for {name}")
    for name, variable in (("bips", "BIP_VECTORS"), ("wycheproof", "WYCHEPROOF_VECTORS")):
        vectors = Path(os.environ[variable])
        require(command(("nix", "hash", "path", vectors), root, capture=True).strip()
                == nodes[name]["locked"]["narHash"], f"{name} vector content drift")
    command(("nix", "flake", "metadata", "--no-update-lock-file", "--no-write-lock-file",
             f"git+file://{root}"), root)


def linked_library(root):
    version = command(("pkg-config", "--modversion", "libsecp256k1"), root, capture=True).strip()
    require(version == "0.8.0", "libsecp256k1 version drift")
    flake = json.dumps(f"git+{root.as_uri()}")
    expected = command(("nix", "eval", "--offline", "--impure", "--raw", "--expr",
                        f"(builtins.getFlake {flake}).inputs.nixpkgs.legacyPackages.x86_64-linux.secp256k1.outPath"),
                       root, capture=True, merge_stderr=False).strip()
    pinned = (Path(expected) / "lib/libsecp256k1.so").resolve(strict=True)
    executable = ".lake/build/bin/btc-policy-verify"
    dynamic = command(("readelf", "-d", executable), root, capture=True)
    tags = re.findall(r"\((?:RUNPATH|RPATH)\)[^\n]*\[([^\]\n]*)\]", dynamic)
    require(len(tags) == 1, f"{executable}: expected one ELF library search path")
    paths = [Path(path) for path in tags[0].split(":")]
    store = Path("/nix/store")
    require(all(path.is_relative_to(store) and path.resolve().is_relative_to(store) for path in paths),
            f"{executable}: library search path outside the Nix store: {tags[0]}")
    require(pinned.parent in paths, f"{executable}: pinned libsecp256k1 directory missing from ELF")
    for executable in ("secpVectors", "derivationVectors", "btc-policy-verify"):
        linked = command(("ldd", f".lake/build/bin/{executable}"), root, capture=True)
        paths = re.findall(r"^\s*libsecp256k1\.so\S*\s+=>\s+(/\S+)\s", linked, re.M)
        require(len(paths) == 1 and Path(paths[0]).resolve(strict=True) == pinned,
                f"{executable} is not linked to the pinned libsecp256k1:\n{linked}")
        print(f"{executable} linked libsecp256k1 {version}: {pinned}", flush=True)
    verifier_without_openssl(root)


def verifier_without_openssl(root):
    """Every link names the OpenSSL that Lean was built with."""
    linked = command(("ldd", ".lake/build/bin/btc-policy-verify"), root, capture=True)
    require(not re.search(r"^\s*lib(?:ssl|crypto)\.", linked, re.M), f"btc-policy-verify loads OpenSSL:\n{linked}")


def walk_report(output):
    modules = set()
    declarations = 0
    for line in output.splitlines():
        kind, _, value = line.partition(" ")
        if kind == "declarations":
            declarations = int(value)
        elif kind == "module":
            modules.add(value)
        else:
            print(line)
    return modules, declarations


def walk_inventory(root, modules, namespaces):
    for namespace in namespaces:
        # A namespace with a root file must reach it; the operator kit has none.
        expected = {namespace} if (root / f"{namespace}.lean").is_file() else set()
        expected.update(".".join(file.relative_to(root).with_suffix("").parts)
                        for file in (root / namespace).rglob("*.lean"))
        reached = {m for m in modules if m == namespace or m.startswith(namespace + ".")}
        require(expected == reached,
                f"{namespace} module inventory differs: missing {sorted(expected - reached)}, "
                f"extra {sorted(reached - expected)}")


def source_attributes(root, modules):
    # A local compiler rewrite ends with its source scope and leaves no imported attribute entry, and a macro or
    # `Lean.Compiler.CSimp.add` makes one under no attribute at all. So no walked source may hold the word.
    for module in sorted(modules):
        base = root / "packages/btc-codec-lean" if module.startswith("BtcCodec") else root
        source = (base / Path(*module.split("."))).with_suffix(".lean")
        require("csimp" not in source.read_text().lower(), f"csimp named in {module}")


def walk(root):
    modules, declarations = walk_report(command(WALK, root, capture=True))
    walk_inventory(root, modules, ("Verifier",))
    require(declarations > 0 and {"Main", "S25Core.Transaction"} <= modules
            and not any(m == "BtcPolicy" or m.startswith("BtcPolicy.") for m in modules),
            "incomplete declaration walk")
    source_attributes(root, modules)
    print(f"walked {declarations} declarations in {len(modules)} modules")


def node_walk(root):
    output = command(WALK, root, capture=True, extra_env={"BTC_POLICY_WALK_ROOT": "node"})
    modules, declarations = walk_report(output)
    walk_inventory(root, modules, ("Node", "S25Core"))
    require(declarations > 0 and "Node.Main" in modules, "incomplete node declaration walk")
    source_attributes(root, modules)
    print(f"walked {declarations} declarations in {len(modules)} node modules")


def operator_walk(root):
    output = command(WALK, root, capture=True, extra_env={"BTC_POLICY_WALK_ROOT": "operator"})
    modules, declarations = walk_report(output)
    walk_inventory(root, modules, ("Operator",))
    require(declarations > 0 and "Operator.Main" in modules, "incomplete operator declaration walk")
    source_attributes(root, {module for module in modules if module.startswith("Operator.")})
    print(f"walked {declarations} declarations in {len(modules)} operator modules")


def node_smoke(root):
    """Each installed program prints its usage for --help and refuses anything it does not know."""
    with TemporaryDirectory(prefix="node-smoke-", dir=os.environ.get("TMPDIR") or root / ".lake") as folder:
        directory = Path(folder)
        cwd = directory / "cwd"
        cwd.mkdir()
        for name, modes in (("btc-policy-node", ("--endpoint HOST:PORT",)),
                            ("btc-policy-operator", (
                                "setup", "spend plan", "spend submit", "refresh plan",
                                "refresh submit", "freeze", "test-sign", "recover plan", "recover finalize",
                                "key new", "escape-wallet init", "escape-wallet serve", "status", "pending", "watch",
                                "backup challenge", "backup verify", "retire plan",
                                "rotate plan", "rotate sweep", "rotate complete", "receive", "balance"))):
            executable = directory / name
            command(("install", "-m", "0755", root / ".lake/build/bin" / name, executable), root)
            linked = command(("ldd", executable), root, capture=True)
            loaded = re.findall(r"^\s*lib(?:ssl|crypto)\.so\S*\s+=>\s+(/\S+)/lib(?:ssl|crypto)\.", linked, re.M)
            require(loaded == [os.environ["OPENSSL_LIB"]] * 2, f"{name} does not load the pinned OpenSSL:\n{linked}")
            usage = subprocess.run((executable, "--help"), cwd=cwd, env={}, text=True, capture_output=True)
            require(usage.returncode == 0 and not usage.stderr and usage.stdout.startswith(f"Usage: {name} --help\n")
                    and all(f"{name} {mode}" in usage.stdout for mode in modes),
                    f"{name} smoke: unexpected help: {usage}")
            for args in ((), ("--unknown",), ("--config",), ("--help", "extra")):
                result = subprocess.run((executable, *args), cwd=cwd, env={}, text=True, capture_output=True)
                require((result.returncode, result.stdout, result.stderr) == (2, "", usage.stdout),
                        f"{name} smoke: unexpected output or exit for {args}: {result}")
        print("installed node and operator: help and usage passed", flush=True)


@contextmanager
def scratch_copy(root, name):
    with TemporaryDirectory(prefix=f"control-{name}-", dir=os.environ.get("TMPDIR") or root / ".lake") as directory:
        scratch = Path(directory)
        if name in REGISTRY_CONTROLS:
            paths = tracked_paths(root)
            for path in paths:
                source = root / path
                if source.exists() or source.is_symlink():
                    (scratch / path).parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(source, scratch / path, follow_symlinks=False)
            git(scratch, "init", "-q", own_index=True)
            git(scratch, "add", "-f", "--all", own_index=True)
            yield scratch
            return
        if name in NODE_RECORD_CONTROLS:
            shutil.copy2(root / "README.md", scratch / "README.md", follow_symlinks=False)
            for dirname in ("conformance", "docs", "tests", "Tests", "tools", "S25Proofs", "S25Exhibits", "Node", "Verifier"):
                shutil.copytree(root / dirname, scratch / dirname, symlinks=True,
                                ignore=shutil.ignore_patterns(".lake"))
            yield scratch
            return
        if name in RECORD_CONTROLS:
            for filename in ("Main.lean", "README.md"):
                shutil.copy2(root / filename, scratch / filename, follow_symlinks=False)
            for dirname in ("Verifier", "Tests", "c", "conformance", "docs", "tests", "tools"):
                shutil.copytree(root / dirname, scratch / dirname, symlinks=True,
                                ignore=shutil.ignore_patterns(".lake"))
            yield scratch
            return
        for filename in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "flake.nix", "flake.lock",
                         "Verifier.lean", "Main.lean", "Node.lean", "S25Core.lean"):
            shutil.copy2(root / filename, scratch / filename, follow_symlinks=False)
        for dirname in ("Verifier", "Node", "Operator", "S25Core", "Tests", "tests", "tools", "c", "packages"):
            shutil.copytree(root / dirname, scratch / dirname, symlinks=(dirname == "tests"),
                            ignore=shutil.ignore_patterns(".lake"))
        if name.startswith("federation-"):
            shutil.copytree(root / "S25Proofs", scratch / "S25Proofs")
        for cache in (Path(".lake/build"), Path("c/.lake"), Path("packages/btc-codec-lean/.lake")):
            if (root / cache).is_dir():
                copy_build(root, scratch, cache)
        yield scratch


def copy_build(root, scratch, cache):
    (scratch / cache.parent).mkdir(parents=True, exist_ok=True)
    subprocess.run(("cp", "-a", "--reflink=auto", root / cache, scratch / cache.parent), check=True)


def replace_once(file, old, new):
    source = file.read_text()
    require(source.count(old) == 1, f"control anchor must occur once in {file.name}")
    file.write_text(source.replace(old, new))


def expect_failure(args, root, diagnostic, *, exact=False, extra_env=None):
    try:
        command(args, root, capture=True, extra_env=extra_env)
    except subprocess.CalledProcessError as error:
        lines = error.stdout.splitlines()
        matches = [line for line in lines if (line == diagnostic if exact else diagnostic in line)]
        require(error.returncode == 1 and matches,
                f"control failed for another reason: {error}\n{error.stdout}")
        print(matches[0], flush=True)
    else:
        raise GateError(f"planted control passed: {diagnostic}")


def expect_walk_rejection(root, diagnostic):
    try:
        walk(root)
    except GateError as error:
        require(diagnostic in str(error), f"walk control failed for another reason: {error}")
        print(error, flush=True)
    else:
        raise GateError(f"planted walk control passed: {diagnostic}")


def inventory(directory):
    result = {}
    for path in directory.rglob("*"):
        if path.is_symlink():
            contents = ("symlink", os.readlink(path))
        else:
            contents = None if path.is_dir() else path.read_bytes()
        result[path.relative_to(directory)] = contents
    return result


def reader_fixtures(root):
    with TemporaryDirectory(prefix="reader-fixtures-",
                            dir=os.environ.get("TMPDIR") or root / ".lake") as directory:
        generated = Path(directory) / "sets"
        command((sys.executable, "-B", "-I", "tests/generate_reader_sets.py", generated), root)
        recorded = inventory(root / "tests/reader_sets")
        require(recorded == inventory(generated), "reader fixture regeneration drift")


def validator_fixtures(root):
    with TemporaryDirectory(prefix="validator-fixtures-",
                            dir=os.environ.get("TMPDIR") or root / ".lake") as directory:
        generated = Path(directory) / "cases"
        command((sys.executable, "-B", "-I", "tests/generate_validator_cases.py", generated), root)
        require(inventory(root / "tests/validator_cases") == inventory(generated),
                "validator fixture regeneration drift")


def derivation_fixtures(root):
    with TemporaryDirectory(prefix="derivation-fixtures-",
                            dir=os.environ.get("TMPDIR") or root / ".lake") as directory:
        generated = Path(directory) / "derivation_vectors.tsv"
        command((sys.executable, "-IB", "tests/generate_derivation_vectors.py", generated), root)
        require(generated.read_bytes() == (root / "tests/derivation_vectors.tsv").read_bytes(),
                "derivation fixture regeneration drift")


def validator_control_build(scratch, name):
    command(("lake", "build", "validatorCases"), scratch)


def reader_controls(plant):
    revision = "    fromCheck (checkRevision text)\n"
    schema = "    let manifest ← fromCheck (decodeManifest text .endorsed cold)\n"
    descriptor = "    let descriptor ← readText directory .descriptor\n"
    endorsed = ("  for (entry, i) in m.nodes.toList.zipIdx do\n"
                "    let hex := entry.channelEndorsement\n")
    controls = (
        ("revision-after-schema", revision + schema, schema + revision,
         "revision-newer", "revision:unsupported", "schema:wrong-type:nodes"),
        ("revision-after-sibling", revision + schema + descriptor, descriptor + revision + schema,
         "revision-newer-missing-siblings", "revision:unsupported", "artifact:descriptor.txt:missing"),
        ("condition-1", "  let parsed ← checkDescriptor descriptor m.vaultDescriptor\n",
         "  let parsed ← (DescriptorGrammar.parse descriptor).mapError Refusal.descriptor\n",
         "descriptor-mismatch", "descriptor-mismatch", "accepted"),
        ("condition-2", "  let template ← checkTemplate parsed\n",
         "  let template : VaultTemplate := {\n"
         "    descriptor := parsed.canonical\n"
         "    userKey := \"\"\n"
         "    threshold := m.t.toNat\n"
         "    nodeKeys := m.nodes.toList.map (·.signingPubkey)\n"
         "    recoveryTimelock := m.recoveryTimelock.toNat\n"
         "    recoveryKeys := []\n"
         "  }\n",
         "template-not-wsh", "template:not-wsh", "accepted"),
        ("condition-3", "  checkWalletId m wallet walletId\n", "",
         "wallet-sibling", "wallet-id-mismatch", "accepted"),
        ("condition-4", "  checkClaims m template\n", "",
         "claim-t", "template-claims-mismatch", "accepted"),
        ("condition-5", "  let (network, escape) ← checkNetwork m cold\n",
         "  let (network, escape) := (1, (DescriptorGrammar.parse m.escapeDescriptor).toOption.elim (.bare .zero) (·.output))\n",
         "network-escape-flavor", "destination:escape:expected-xpub:got-tpub", "accepted"),
        ("condition-6", "  checkCoordinator m coordinator\n", "",
         "coordinator-mismatch", "coordinator-mismatch", "accepted"),
        ("coordinator-uppercase-admitted", "  unless sibling == hexEncode key do throw .coordinatorPoint\n"
         "  unless manifest.coordinatorAuthPubkey == sibling do", "  unless manifest.coordinatorAuthPubkey == hexEncode key do",
         "coordinator-uppercase", "coordinator-point", "accepted"),
        ("coordinator-recovery-key-admitted", "template.nodeKeys ++ template.recoveryKeys).contains coordinator",
         "template.nodeKeys).contains coordinator",
         "coordinator-recovery-key", "coordinator-role-collision", "accepted"),
        ("condition-7", "  checkNodes m template\n", "",
         "node-id", "node-id:0", "accepted"),
        ("condition-8", "  checkManifestHash m hash checked.manifestHash\n", "",
         "hash-sibling", "manifest-hash-mismatch", "accepted"),
        ("endorsements-accepted", "    (Secp.verify key signature digest).mapError (endorsementFailure i)\n",
         "", "endorsement-corrupt-0", "endorsement:verification:0", "accepted"),
        ("first-endorsement-only", endorsed, endorsed.replace("m.nodes.toList.zipIdx", "(m.nodes.toList.take 1).zipIdx"),
         "endorsement-corrupt-1", "endorsement:verification:1", "accepted"),
        ("zero-lock-admitted", "  if !RecoverySequence.valid lock then throw (.template .zeroLock)\n", "",
         "template-zero-lock", "template:zero-lock", "accepted"),
        ("independence-unchecked",
         "  (ManifestIndependence.check m.escapeDescriptor m.hotAllowlist roles m.maxDerivationIndex.toNat).mapError\n"
         "    Refusal.independence\n", "",
         "independence-unranged-cosigner", "independence:unranged-cosigner", "accepted"),
    )
    for name, original, mutant, case, expected, observed in controls:
        @plant(name)
        def run(scratch, original=original, mutant=mutant, case=case, expected=expected, observed=observed):
            replace_once(scratch / "Verifier/Reader.lean", original, mutant)
            command(("lake", "build", "readerCases"), scratch)
            expect_failure((sys.executable, "-I", "tests/run_reader_cases.py", case), scratch,
                           f"reader mismatch: {case}: expected {expected}, got {observed}")
    limits = (
        ("integer-range-widened", "StrictJson", "def maxInteger : Nat := 9007199254740991",
         "def maxInteger : Nat := 18446744073709551615", "integer-hot-window-secs", "json:unsafe-integer"),
        ("descriptor-depth-widened", "DescriptorGrammar", "def maxDepth : Nat := 32", "def maxDepth : Nat := 33",
         "destination-nested-33", "destination:hot[0]:too-deep"),
        ("independence-shared-origin-admitted", "ManifestIndependence", "fingerprints.eraseDups != fingerprints || ", "",
         "independence-shared-fingerprint", "independence:fingerprint"),
    )
    for name, module, original, mutant, case, expected in limits:
        @plant(name)
        def run(scratch, module=module, original=original, mutant=mutant, case=case, expected=expected):
            replace_once(scratch / f"Verifier/{module}.lean", original, mutant)
            command(("lake", "build", "readerCases"), scratch)
            expect_failure((sys.executable, "-I", "tests/run_reader_cases.py", case), scratch,
                           f"reader mismatch: {case}: expected {expected}, got accepted")
    # MAN-4 and MAN-11: each mutant admits one routable endpoint the manifest must not carry.
    forms = (
        ("endpoint-ipv6-loopback-admitted", 'host != "::" && host != "::1" && ', 'host != "::" && ', "ipv6-loopback"),
        ("endpoint-mapped-loopback-admitted", ' &&\n      (host.splitOn ".").head? != some "::ffff:127"', "",
         "ipv6-mapped-loopback"),
        ("endpoint-ipv6-noncanonical-admitted", "(ipv6Groups address).map renderIPv6 == some address",
         "(ipv6Groups address).isSome", "ipv6-uncompressed"),
        ("endpoint-localhost-admitted", 'guard ((host.splitOn ".").getLast? != some "localhost")', "pure ()",
         "name-localhost"),
        ("endpoint-uppercase-name-admitted", "c.isDigit || ('a' ≤ c && c ≤ 'z')", "c.isAlphanum", "name-uppercase"),
    )
    for name, original, mutant, case in forms:
        @plant(name)
        def run(scratch, original=original, mutant=mutant, case=f"endpoint-routable-{case}"):
            replace_once(scratch / "Verifier/SocketAddress.lean", original, mutant)
            command(("lake", "build", "readerCases"), scratch)
            expect_failure((sys.executable, "-I", "tests/run_reader_cases.py", case), scratch,
                           f"reader mismatch: {case}: expected node-endpoint:0, got accepted")


def validator_controls(plant):
    stage2 = "stage-2:refresh:"
    seed = "refresh-one-input"
    mutations = (
        ("wallet-hint-ignored", "Request",
         "  unless hexDecode hint == some sealedId do throw .walletIdMismatch\n", "",
         "wallet-id-hint", "expected request:wallet-id-mismatch, got accepted"),
        ("implicit-sighash", "Validate",
         "psbt.inputs.all (·.sighash == some 1)", "psbt.inputs.all (fun input => input.sighash.getD 1 == 1)",
         "sighash-missing", "expected " + stage2 + "sighash-type, got accepted"),
        ("non-witness-utxo-admitted", "Validate",
         "  guard (id == input.txid)\n", "",
         "non-witness-utxo", "expected " + stage2 + "non-witness-utxo, got accepted"),
        ("signer-parent-optional", "Validate",
         "    if parents == .required && fields.parent.isNone then throw .missingNonWitnessUtxo\n", "",
         "non-witness-utxo-missing", "expected " + stage2 + "missing-non-witness-utxo, got accepted"),
        ("witness-utxo-unproved", "Validate",
         "    unless proved.all (· == claimed) do throw .nonWitnessUtxo\n", "",
         "non-witness-utxo-amount", "expected " + stage2 + "non-witness-utxo, got accepted"),
        ("unsealed-witness-script", "Validate",
         "  unless psbt.inputs.all (fun input => input.witnessScript.all (· == scriptCode)) do throw .witnessScript\n", "",
         "witness-script", "expected " + stage2 + "witness-script, got accepted"),
        ("duplicate-outpoint-accepted", "Validate",
         "    if outpoints.contains point then throw .duplicateOutpoint\n", "",
         "duplicate-outpoint", "expected " + stage2 + "duplicate-outpoint, got accepted"),
        ("overspend-wrap", "Validate",
         "  if totalOut > totalIn then throw .overspend",
         "  if totalOut.toUInt64 > totalIn.toUInt64 then throw .overspend",
         "overspend-wide", "expected " + stage2 + "overspend, got " + stage2 + "PSBT_INCONSISTENT:psbt_consistency"),
        ("vault-change-in-outflow", "Validate",
         "sum + if output.script == vaultScript then 0 else output.amount", "sum + output.amount",
         seed, "display differs"),
        ("missing-display-output", "Validate",
         "for (output, i) in tx.outputs.zipIdx do", "for (output, i) in tx.outputs.zipIdx.pop do",
         "refresh-two-inputs", "display differs"),
        ("wrong-sighash-amount", "Validate",
         "common.digest input scriptCode prevout.amount",
         "common.digest input scriptCode ((psbt.tx.outputs[0]?.map (·.amount)).getD 0)",
         "refresh-two-inputs", "digests differ"),
        ("short-sighash-script", "Validate",
         "common.digest input scriptCode prevout.amount",
         "common.digest input (scriptCode.extract 0 (scriptCode.size - 1)) prevout.amount",
         seed, "digests differ"),
        ("base64-trailing-bits-accepted", "Request",
         "final && c &&& 3 == 0", "final",
         "base64-trailing-bits", "expected " + stage2 + "base64, got accepted"),
        ("foreign-input-owned", "Validate",
         "  if claimed.any (·.script != vaultScript) then throw (.policy .UNKNOWN_INPUT .inputOwnership)\n", "",
         "foreign-input", "expected " + stage2 + "UNKNOWN_INPUT:input_ownership, got accepted"),
        ("wrong-refresh-class", "Validate",
         "  let some role := classify kinds | throw .transactionClass\n  return role",
         "  let some _ := classify kinds | throw .transactionClass\n  return .escape",
         seed, "expected accepted, got stage-3:refresh:PSBT_INCONSISTENT:transaction_class"),
        ("refresh-input-bound", "Validate", "tx.inputs.size ≤ 24", "tx.inputs.size ≤ 25",
         "refresh-too-many-inputs", "expected stage-3:refresh:PSBT_INCONSISTENT:transaction_class, got accepted"),
        ("refresh-version-unchecked", "Validate", "tx.inputs.size ≤ 24 && tx.version == 2 &&",
         "tx.inputs.size ≤ 24 &&",
         "refresh-version", "expected stage-3:refresh:PSBT_INCONSISTENT:transaction_class, got accepted"),
    )
    for name, file, old, new, case, diagnostic in mutations:
        @plant(name)
        def run(scratch, name=name, file=file, old=old, new=new, case=case, diagnostic=diagnostic):
            replace_once(scratch / f"Verifier/{file}.lean", old, new)
            validator_control_build(scratch, name)
            expect_failure((sys.executable, "-I", "tests/run_validator_cases.py", case), scratch,
                           f"validator mismatch: {case}: {diagnostic}")


    @plant("miniscript-type-unchecked")
    def run(scratch):
        replace_once(scratch / "Verifier/DescriptorGrammar.lean", "(script.kind tap).any (·.base == .b) && ", "")
        command(("lake", "build", "validatorCases", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/run_validator_cases.py"), scratch,
                       "validator mismatch: descriptor BIP387 wsh(multi_a(")


def spend_controls(plant):
    spend = "stage-2:spend:"
    escape = "stage-2:escape:"
    destinations = (
        "  if let some index := kinds.findIdx? (· == .unknown) then\n"
        "    if (psbt.outputs[index]?.map (·.hasDerivation)).getD false then\n"
        "      throw (.policy .CHANGE_NOT_DERIVABLE .destinations)\n"
        "    throw (.policy .DEST_NOT_ALLOWED .destinations)\n"
    )
    dust = (
        "  -- `SPN-26`, after policy evaluation: `CHN-19`'s dust threshold for each output's own script type.\n"
        "  if tx.outputs.any (fun output => !S25.aboveDust S25.dustRelayFee ⟨output.script.data.toList, output.amount⟩) then\n"
        "    throw (.policy .PSBT_INCONSISTENT .psbtConsistency)\n"
    )
    totals = (
        "  let totalIn : Nat := claimed.foldl (fun sum output => sum + output.amount) 0\n"
        "  let totalOut : Nat := tx.outputs.foldl (fun sum output => sum + output.amount) 0\n"
    )
    budget = (
        "  -- `POL-11`: a Hot member is charged its fee too. Refresh and the Escape are not charged.\n"
        "  let outflow := hotOutflow (kinds.zip (tx.outputs.toList.map (·.amount)))\n"
        "  if kinds.contains .hot && !kinds.contains .escape && outflow + (totalIn - totalOut) > vault.hotMaxPerTx then\n"
        "    throw (.policy .HOT_BUDGET_EXCEEDED .hotBudget)\n"
    )
    fee = (
        "  if totalIn < totalOut then throw (.policy .PSBT_INCONSISTENT .psbtConsistency)\n"
        "  if (totalIn - totalOut) * 100 > 10 * totalIn then throw (.policy .FEE_EXCEEDS_CAP .feeCap)\n"
    )
    outpoints = (
        "  unless !spend.outpoints.isEmpty && spend.outpoints.size == escape.outpoints.size &&\n"
        "      spend.outpoints.toArray.all escape.outpoints.contains do"
    )
    coverage = "  unless delivered * 100 ≥ total * vault.escapeCoveragePct do throw (.escape .transactionClass)\n"
    spend_first = "  let spend ← (readMember vault parents primary).mapError ValidationRefusal.spend\n"
    escape_second = "  let escape ← (readMember vault parents recovery).mapError ValidationRefusal.escape\n"
    escape_class = escape + "PSBT_INCONSISTENT:escape:transaction_class"
    mutations = (
        ("budget-before-destination", destinations + totals + fee + budget + dust,
         totals + budget + destinations + fee + dust,
         "spend-spend-destination-before-budget", spend + "DEST_NOT_ALLOWED:destination_allowlist",
         spend + "HOT_BUDGET_EXCEEDED:hot_budget"),
        ("dust-output-admitted", dust, "", "spend-spend-dust-output",
         spend + "PSBT_INCONSISTENT:psbt_consistency", "accepted"),
        ("flat-dust-floor", dust,
         dust.replace("!S25.aboveDust S25.dustRelayFee ⟨output.script.data.toList, output.amount⟩", "output.amount < 330"),
         "spend-dust-p2wpkh-at-threshold", "accepted", spend + "PSBT_INCONSISTENT:psbt_consistency"),
        ("dust-before-policy", totals + fee + budget + dust, dust + totals + fee + budget,
         "spend-spend-budget-before-dust", spend + "HOT_BUDGET_EXCEEDED:hot_budget",
         spend + "PSBT_INCONSISTENT:psbt_consistency"),
        ("budget-before-fee", fee + budget, budget + fee,
         "spend-escape-fee-before-budget", escape + "FEE_EXCEEDS_CAP:escape:fee_cap",
         escape + "HOT_BUDGET_EXCEEDED:escape:hot_budget"),
        ("hot-charge-omits-fee", "outflow + (totalIn - totalOut) > vault.hotMaxPerTx", "outflow > vault.hotMaxPerTx",
         "spend-spend-budget-over", spend + "HOT_BUDGET_EXCEEDED:hot_budget", "accepted"),
        ("mixed-class-admitted", "  else if targets.all (· == .hot) then some .hot\n  else none",
         "  else some .hot", "spend-spend-mixed", spend + "PSBT_INCONSISTENT:transaction_class", "accepted"),
        ("ordered-pair-outpoints", outpoints,
         "  let points := fun tx : Transaction => tx.inputs.map (fun input => (input.txid, input.vout))\n"
         "  unless !spend.outpoints.isEmpty && points spend.psbt.tx == points escape.psbt.tx do",
         "spend-reordered-inputs", "accepted", "stage-3:group:input-set"),
        ("self-pair-admitted", "  if spend.psbt.tx == escape.psbt.tx then throw (.spendRule .selfPair)\n",
         "  if spend.psbt.tx == escape.psbt.tx then return ()\n",
         "spend-self-pair", "stage-3:group:self-pair", escape_class),
        ("spend-locktime-admitted", "  unless spend.psbt.tx.lockTime == 0 do throw .spendLockTime\n", "",
         "spend-primary-locktime", "stage-5:spend:locktime", "accepted"),
        ("spend-version-admitted", "  unless spend.psbt.tx.version == 2 do throw .spendVersion\n", "",
         "spend-primary-version", "stage-5:spend:version", "accepted"),
        ("escape-locktime-admitted", "  unless escape.psbt.tx.lockTime == 0 do throw .escapeLockTime\n", "",
         "spend-escape-locktime", "stage-5:escape:locktime", "accepted"),
        ("escape-version-admitted", "  unless escape.psbt.tx.version == 2 do throw .escapeVersion\n", "",
         "spend-escape-version", "stage-5:escape:version", "accepted"),
        ("escape-sequence-admitted",
         "  unless escape.psbt.tx.inputs.all (·.sequence == escapeSequence) do throw (.spendRule .sequence)\n",
         "", "spend-escape-sequence-1", "stage-3:escape:sequence", "accepted"),
        ("escape-coverage-unchecked", coverage, "", "spend-escape-below-coverage", escape_class, "accepted"),
        ("escape-coverage-strict", coverage, coverage.replace("≥", ">"),
         "spend-escape-coverage-floor", "accepted", escape_class),
        ("escape-check-unprefixed", '"stage-2:escape:" ++ reason.code "escape:"',
         '"stage-2:escape:" ++ reason.code',
         "spend-escape-stranger", escape + "DEST_NOT_ALLOWED:escape:destination_allowlist",
         escape + "DEST_NOT_ALLOWED:destination_allowlist"),
        ("escape-before-spend", spend_first + escape_second, escape_second + spend_first,
         "spend-spend-before-escape", spend + "DEST_NOT_ALLOWED:destination_allowlist", escape + "base64"),
    )
    for name, original, mutant, case, expected, observed in mutations:
        @plant(name)
        def run(scratch, name=name, original=original, mutant=mutant, case=case,
                expected=expected, observed=observed):
            replace_once(scratch / "Verifier/Validate.lean", original, mutant)
            validator_control_build(scratch, name)
            expect_failure((sys.executable, "-IB", "tests/run_validator_cases.py", case), scratch,
                           f"validator mismatch: {case}: expected {expected}, got {observed}", exact=True)


def destination_controls(plant):
    spend_stranger = "stage-2:spend:DEST_NOT_ALLOWED:destination_allowlist"
    escape_stranger = "stage-2:escape:DEST_NOT_ALLOWED:escape:destination_allowlist"
    mutations = (
        ("exclusive-destination-bound", "DestinationScan", "stop := scanStop max path.wildcard",
         "stop := scanStop (max - 1) path.wildcard", "spend-escape-several-outputs", "accepted", escape_stranger),
        ("first-multipath-only", "DestinationScan", "for (path, branch) in descriptor.paths.zipIdx do",
         "for (path, branch) in (descriptor.paths.extract 0 1).zipIdx do",
         "spend-hot-multipath-three", "accepted", spend_stranger),
        ("output-hint-admits", "Validate",
         "vault.maxDerivationIndex (tx.outputs.map (·.script))",
         "vault.maxDerivationIndex ((tx.outputs.zip psbt.outputs).map fun (output, map) =>\n"
         "      if map.hasDerivation then vaultScript else output.script)",
         "refresh-stranger-hint", "stage-2:refresh:CHANGE_NOT_DERIVABLE:verified_change", "accepted"),
        ("last-output-hint", "Validate",
         "    if (psbt.outputs[index]?.map (·.hasDerivation)).getD false then",
         "    if (psbt.outputs.back?.map (·.hasDerivation)).getD false then",
         "spend-escape-first-plain", escape_stranger,
         "stage-2:escape:CHANGE_NOT_DERIVABLE:escape:verified_change"),
        ("vault-output-count-dropped", "Validate",
         "  unless (kinds.filter (· == .vault)).length ≤ tx.inputs.size do throw .transactionClass\n", "",
         "vault-output-count", "stage-2:refresh:PSBT_INCONSISTENT:transaction_class", "accepted"),
        ("unsorted-sortedmulti", "DestinationScript", "let ordered := if sorted then",
         "let ordered := if false && sorted then", "spend-hot-wsh-sortedmulti", "accepted", spend_stranger),
    )
    for name, file, before, after, case, expected, observed in mutations:
        @plant(name)
        def run(scratch, name=name, file=file, before=before, after=after, case=case,
                expected=expected, observed=observed):
            replace_once(scratch / f"Verifier/{file}.lean", before, after)
            validator_control_build(scratch, name)
            expect_failure((sys.executable, "-IB", "tests/run_validator_cases.py", case), scratch,
                           f"validator mismatch: {case}: expected {expected}, got {observed}")

    @plant("abort-underivable-index")
    def run(scratch):
        path = scratch / "Verifier/DestinationScan.lean"
        # The public fixture matches at index 1. Inject an unusable index 0 without
        # searching for a random curve tweak at infinity, then test the same scan twice.
        derive = "    let some script ← prepared.derive index | continue"
        injected = "    let some script ← (if index == 0 then pure none else prepared.derive index) | continue"
        replace_once(path, derive, injected)
        case = "spend-hot-sh-wpkh"
        test = (sys.executable, "-IB", "tests/run_validator_cases.py", case)
        command(("lake", "build", "validatorCases"), scratch)
        command(test, scratch)
        replace_once(path, injected, injected.replace("| continue", "| return (false, scan)"))
        command(("lake", "build", "validatorCases"), scratch)
        expect_failure(test, scratch, f"validator mismatch: {case}: expected accepted, got {spend_stranger}")


def derivation_controls(plant):
    mutations = (
        ("sha512-round", "Verifier/SHA512.lean", "0x428a2f98d728ae22", "0x428a2f98d728ae23",
         "sha512-abc", "expected "),
        ("ripemd160-round", "Verifier/RIPEMD160.lean", "0x5a827999", "0x5a827998",
         "ripemd160-1", "expected "),
        ("hmac-swapped-inputs", "Verifier/HMAC.lean", "  let mac := fun block => do\n",
         "  let (key, message) := (message, key)\n  let mac := fun block => do\n",
         "rfc4231-1", "expected "),
        ("stale-chain-code", "Verifier/BIP32.lean", "current ← current.deriveChild step",
         "current ← ({ current with chainCode := parent.chainCode }).deriveChild step",
         "path-fixed", "expected "),
        ("failed-tweak-unchanged", "Verifier/Secp.lean", "  | .error 12 => .error .notDerivable",
         "  | .error 12 => .ok key", "tweak-order", "expected not-derivable, got tweak-order\t03"),
        ("unchecked-tweak-length", "c/secp.c", "    if (lean_sarray_size(tweak) != 32) {",
         "    if (0) {", "tweak-length", "expected bad-tweak-length, got tweak-length\t03"),
    )
    for name, file, old, new, case, diagnostic in mutations:
        @plant(name)
        def run(scratch, file=file, old=old, new=new, case=case, diagnostic=diagnostic):
            replace_once(scratch / file, old, new)
            command(("lake", "build", "derivationVectors"), scratch)
            expect_failure((sys.executable, "-IB", "tests/run_derivation_vectors.py", case), scratch,
                           f"derivation mismatch: {case}: {diagnostic}")

    @plant("unlisted-secp-extern")
    def run(scratch):
        replace_once(scratch / "Verifier/Secp.lean", "\nend Verifier.Secp\n",
                     '\n@[extern "lean_uint32_add"]\n'
                     'def unlisted (a b : UInt32) : UInt32 := a + b\n\nend Verifier.Secp\n')
        command(("lake", "build", "+Main"), scratch)
        expect_failure(WALK, scratch, "Verifier.Secp.unlisted has an extern attribute")


RECORD_CONTROLS = {
    "record-unknown-case", "record-orphan-case", "record-refusal-word", "display-output-word",
}
NODE_RECORD_CONTROLS = {
    "node-record-unknown-plant", "node-record-plant-elsewhere", "node-record-missing-source",
    "node-record-run-skips-source", "node-record-uncited-assertion", "node-record-orphan-evidence",
    "node-record-unknown-theorem", "node-record-comment-assertion",
    "node-record-plant-unused-literal", "node-record-missing-journey",
}
VALIDATOR_CONTROL_GROUPS = (
    validator_controls, derivation_controls, destination_controls, spend_controls,
)


def validator_record(root):
    names = set(RECORD_CONTROLS)

    def plant(name):
        names.add(name)
        return lambda action: action

    for group in VALIDATOR_CONTROL_GROUPS:
        group(plant)
    checker = runpy.run_path(str(root / "tools/check_validator_record.py"))
    checker["check"](root, control_cases().keys(), names, {name for name, _ in CHECKS}, command, require)


def record_controls(plant):
    checker = (sys.executable, "-I", "tools/gate.py", "--validator-record")
    record = "conformance/transaction-group-validator.yml"

    @plant("record-unknown-case")
    def run(scratch):
        replace_once(scratch / record, "validator:vault-before-request", "validator:absent-request-control")
        expect_failure(checker, scratch, "unknown evidence reference: validator:absent-request-control")

    @plant("record-orphan-case")
    def run(scratch):
        replace_once(scratch / record, "  test_refs:\n  - validator:invalid-utf8\n", "  test_refs: []\n")
        expect_failure(checker, scratch, "unreferenced validate cases: invalid-utf8")

    @plant("record-refusal-word")
    def run(scratch):
        replace_once(scratch / "docs/validator.md", "The Escape must use transaction version 2.",
                     "The Escape must use transaction version two.")
        expect_failure(checker, scratch, "refusal explanation differs: stage-5:escape:version")

    @plant("display-output-word")
    def run(scratch):
        path = scratch / "tests/validator_cases/cases.json"
        cases = json.loads(path.read_text())
        cases["refresh-one-input"]["display"] = cases["refresh-one-input"]["display"].replace(
            "  output 0:", "  output 0: transaction", 1)
        path.write_text(json.dumps(cases))
        expect_failure(checker, scratch, "display output contains transaction: refresh-one-input")


def node_record_controls(plant):
    checker = (sys.executable, "-I", "tools/check_node_record.py")
    record = "conformance/minimal-node.yml"
    busy = 'relay-busy-resend: {run: s25-ingress, source: tests/s25_ingress.py, assertion: "S25 relay did not send'

    @plant("node-record-unknown-plant")
    def run(scratch):
        replace_once(scratch / record, "plants: [s25-relay-drops-busy-peer]", "plants: [s25-relay-drops-busy-pear]")
        expect_failure(checker, scratch, "relay-busy-resend: unknown planted control s25-relay-drops-busy-pear")

    @plant("node-record-plant-elsewhere")
    def run(scratch):
        replace_once(scratch / record, "plants: [s25-relay-resend-unwiped]", "plants: [s25-relay-drops-busy-peer]")
        expect_failure(checker, scratch,
                       "relay-copy-wiped: planted control s25-relay-drops-busy-peer does not expect this assertion")

    @plant("node-record-missing-source")
    def run(scratch):
        replace_once(scratch / record, busy, busy.replace("tests/s25_ingress.py", "tests/s25_relay.py"))
        expect_failure(checker, scratch, "relay-busy-resend: missing source tests/s25_relay.py")

    @plant("node-record-run-skips-source")
    def run(scratch):
        replace_once(scratch / record, busy, busy.replace("run: s25-ingress", "run: s25-state"))
        expect_failure(checker, scratch, "relay-busy-resend: s25-state does not run tests/s25_ingress.py")

    @plant("node-record-uncited-assertion")
    def run(scratch):
        replace_once(scratch / record, busy, busy.replace("relay did not send", "relay sent"))
        expect_failure(checker, scratch, "relay-busy-resend: unknown runtime assertion")

    @plant("node-record-orphan-evidence")
    def run(scratch):
        replace_once(scratch / record, "evidence: [relay-busy-resend, ", "evidence: [")
        expect_failure(checker, scratch, "orphan runtime evidence: ['relay-busy-resend']")

    @plant("node-record-unknown-theorem")
    def run(scratch):
        replace_once(scratch / record, "theorems: [S25.law5, ", "theorems: [S25.law7, ")
        expect_failure(checker, scratch, "unknown theorem: S25.law7")

    @plant("node-record-comment-assertion")
    def run(scratch):
        replace_once(scratch / "tests/s25_ingress.py",
                     'raise SystemExit("S25 relay kept its re-send copy after delivery")',
                     '# raise SystemExit("S25 relay kept its re-send copy after delivery")\n'
                     '                        raise SystemExit("relay wipe failure")')
        expect_failure(checker, scratch, "relay-copy-wiped: unknown runtime assertion")

    @plant("node-record-plant-unused-literal")
    def run(scratch):
        replace_once(scratch / "tools/gate.py",
                     's25_partial_failure(scratch, "--relay-busy", '
                     '"S25 relay did not send again to a busy peer")',
                     '_ = "S25 relay did not send again to a busy peer"\n'
                     '        s25_partial_failure(scratch, "--relay-busy", "different assertion")')
        expect_failure(checker, scratch, "relay-busy-resend: planted control s25-relay-drops-busy-peer "
                       "does not expect this assertion")

    @plant("node-record-missing-journey")
    def run(scratch):
        replace_once(scratch / "tests/node/journey.sh",
                     'sh tests/node/live-ram.sh --net python3 -I tests/node/journey.py "$bin"',
                     '# sh tests/node/live-ram.sh --net python3 -I tests/node/journey.py "$bin"')
        expect_failure(checker, scratch, "journey does not execute tests/node/journey.py")


def s25_partial_failure(scratch, flag, diagnostic):
    command(("lake", "build", "node-test"), scratch)
    expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", flag), scratch, diagnostic, exact=True)


def node_controls(plant):
    @plant("s25-partial-ignores-journal-fault")
    def run(scratch):
        replace_once(scratch / "S25Core/Release.lean",
                     "if s.effectJournal.integrityFault then return .refuse s .integrity",
                     "if false then return .refuse s .integrity")
        s25_partial_failure(scratch, "--partial-unit", "node-test: S25 journal integrity fault granted authority")

    @plant("s25-partial-ignores-outbox-cap")
    def run(scratch):
        replace_once(scratch / "S25Core/Release.lean",
                     "next.queueBytes + reservedRelayBytes > cfg.limits.outboxBytes",
                     "next.queueBytes + reservedRelayBytes > cfg.limits.outboxBytes + 1")
        s25_partial_failure(scratch, "--partial-unit", "node-test: S25 outbox cap applied to the wrong authority")

    @plant("s25-escape-pre-witness-ignores-generation")
    def run(scratch):
        replace_once(scratch / "S25Core/Release.lean",
                     "env.preflight.preWitness == some ⟨c.gen, c.checked, env.preflight.stamp⟩",
                     "(env.preflight.preWitness.map PreWitnessEvidence.member) == some c.checked")
        s25_partial_failure(scratch, "--partial-unit",
                            "node-test: S25 Escape accepted stale-generation pre-witness evidence")

    @plant("s25-partial-dispatch-outside-fence")
    def run(scratch):
        replace_once(scratch / "Node/S25State.lean", "shared.partialWriteFence worker entry do",
                     "(fun (start : IO (Option Http.Write)) => start) do")
        s25_partial_failure(scratch, "--partial-expiry", "S25 expired retry wrote socket bytes")

    @plant("s25-partial-poison-unordered")
    def run(scratch):
        replace_once(scratch / "c/node.c",
                     "    if ((atomic_load(&guard->cell) & GUARD_POISONED) != 0 || atomic_load(&interrupted)) {\n",
                     "    if (atomic_load(&interrupted)) {\n")
        replace_once(scratch / "c/node.c",
                     "    while (link->sent < head + body) {\n        if (!wire_ready(link))\n",
                     "    while (link->sent < head + body) {\n        if (monotonic_ms() >= link->deadline)\n")
        s25_partial_failure(scratch, "--partial-race", "S25 poison race wrote socket bytes")

    @plant("s25-poison-skips-sever")
    def run(scratch):
        replace_once(scratch / "c/node.c", "            link_abort(fd);\n", "")
        s25_partial_failure(scratch, "--partial-link-sever", "S25 severed write sent bytes after poison")

    @plant("s25-poison-sever-keeps-queue")
    def run(scratch):
        replace_once(scratch / "c/node.c", "            link_abort(fd);", "            shutdown(fd, SHUT_RDWR);")
        s25_partial_failure(scratch, "--partial-link-sever", "S25 severed write sent bytes after poison")

    @plant("s25-link-unregisters-before-response")
    def run(scratch):
        replace_once(scratch / "c/node.c", "    bool sent = link_send(link, true);\n",
                     "    bool sent = link_send(link, true);\n    link_unregister(link);\n")
        s25_partial_failure(scratch, "--partial-link-sever", "node-test: S25 poison did not sever a registered write")

    @plant("s25-partial-retry-ignores-deadline")
    def run(scratch):
        replace_once(scratch / "S25Core/Release.lean", "if env.nowEff > q.row.originalDeadline then",
                     "if false then")
        s25_partial_failure(scratch, "--partial-expiry", "S25 expired retry wrote socket bytes")

    @plant("s25-partial-txid-before-expiry")
    def run(scratch):
        replace_once(scratch / "S25Core/Release.lean",
                     "  if c.checked.expiry < env.nowEff && !s.delayedKeep c env.nowEff then\n"
                     "    return .refuse (s.evict c.id env.rawWall) .unknownCandidate\n"
                     "  if msg.txid != c.checked.txid then return .refuse s .txid",
                     "  if msg.txid != c.checked.txid then return .refuse s .txid\n"
                     "  if c.checked.expiry < env.nowEff && !s.delayedKeep c env.nowEff then\n"
                     "    return .refuse (s.evict c.id env.rawWall) .unknownCandidate")
        s25_partial_failure(scratch, "--partial-unit",
                            "node-test: S25 partial expiry did not precede txid and atomically refund")

    @plant("s25-partial-signature-hex-unwiped")
    def run(scratch):
        replace_once(scratch / "Node/PartialStore.lean",
                     "Secret.withBytes (value.bytes body) fun raw => do",
                     "(fun use => use (value.bytes body)) fun raw => do")
        s25_partial_failure(scratch, "--partial-hex-heap", "S25 partial receive heap retained signature hex")

    @plant("s25-partial-signature-hex-boxed")
    def run(scratch):
        replace_once(scratch / "Node/PartialStore.lean", "Envelope.lowerHex raw",
                     "(raw.size % 2 == 0 && raw.data.all (fun b => (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)))")
        s25_partial_failure(scratch, "--partial-boxed-heap", "S25 partial receive heap retained boxed signature hex")

    @plant("s25-partial-payload-boxed")
    def run(scratch):
        replace_once(scratch / "Node/S25/Partial.lean", "unless Wire.canonicalBase64 payload do",
                     "unless !payload.data.any Wire.whitespaceByte && Wire.canonicalBase64 payload do")
        s25_partial_failure(scratch, "--partial-boxed-payload", "S25 partial receive heap retained boxed Base64 body")

    @plant("s25-partial-inner-unwiped")
    def run(scratch):
        replace_once(scratch / "Node/S25/Partial.lean", "Secret.withBytes decoded fun decoded => do",
                     "(fun use => use decoded) fun decoded => do")
        s25_partial_failure(scratch, "--partial-inner-heap", "S25 partial receive heap retained inner payload")

    @plant("s25-handoff-skips-recheck")
    def run(scratch):
        replace_once(scratch / "Node/S25State.lean", "shared.latches checked.isSome write", "shared.latches true write")
        s25_partial_failure(scratch, "--handoff-unit", "node-test: S25 handoff raced by arm reached the socket")

    @plant("s25-handoff-unlinked-rpc")
    def run(scratch):
        replace_once(scratch / "Node/S25/Assembly.lean",
                     "Http.postBackend endpoint path (liftM auth.forExchange) payload limit millis fence shared.link",
                     '(Rpc.localCore endpoint "").post path payload limit millis fence')
        s25_partial_failure(scratch, "--handoff-race", "S25 poison race handed transaction bytes to the backend")

    @plant("s25-export-ignores-session")
    def run(scratch):
        replace_once(scratch / "S25Core/Release.lean",
                     "session.authenticated && session.authorized", "session.authorized")
        s25_partial_failure(scratch, "--handoff-unit", "node-test: S25 Escape exported with an unauthenticated session")

    @plant("s25-operator-proof-unchecked")
    def run(scratch):
        replace_once(scratch / "Node/S25/Operator.lean",
                     "if proven then return some answer", "if fresh then return some answer")
        s25_partial_failure(scratch, "--handoff-operator-impostor",
                            "S25 unproven escape operator was sent the parent: impostor")

    @plant("s25-operator-receipt-unchecked")
    def run(scratch):
        replace_once(scratch / "Node/S25/Operator.lean",
                     "if status != 200 then return .refused",
                     "if status == 200 then return .broadcast\n        if status != 200 then return .refused")
        s25_partial_failure(scratch, "--handoff-operator-unreceipted",
                            "node-test: S25 escape operator reply recorded wrongly: unreceipted")

    @plant("s25-operator-contacted-early")
    def run(scratch):
        replace_once(scratch / "Node/S25/Assembly.lean", " && state.pastHorizon shared.config env.nowEff &&", " &&")
        s25_partial_failure(scratch, "--handoff-unit",
                            "node-test: S25 escape operator was contacted without a due fee shortfall")

    @plant("s25-export-pre-horizon")
    def run(scratch):
        replace_once(scratch / "S25Core/Release.lean", "nowEff > s.overlayDeadline + cfg.policy.deliveryHorizon",
                     "nowEff ≥ s.overlayDeadline + cfg.policy.deliveryHorizon")
        s25_partial_failure(scratch, "--handoff-unit", "node-test: S25 Escape exported at the local horizon")

    @plant("s25-settlement-unmarks-terminal")
    def run(scratch):
        replace_once(scratch / "S25Core/Lifecycle.lean", "then { c with terminal := true } else c)",
                     "then { c with terminal := true } else { c with terminal := false })")
        s25_partial_failure(scratch, "--handoff-unit", "node-test: S25 terminal Hot or its Hold revived after eviction")

    @plant("s25-lineage-ignores-edge-cap")
    def run(scratch):
        replace_once(scratch / "S25Core/Escape.lean", "member.inputs.length ≤ bounds.edges⟩", "true⟩")
        s25_partial_failure(scratch, "--handoff-unit",
                            "node-test: S25 Escape lineage bound differs from the normative walk")

    @plant("s25-lineage-walks-after-stop")
    def run(scratch):
        replace_once(scratch / "S25Core/Escape.lean",
                     "if lc.complete then s.sweep bounds c lc selected else selected.filter s.unmasked",
                     "s.sweep bounds c lc selected")
        s25_partial_failure(scratch, "--handoff-unit",
                            "node-test: S25 stopped target walk still walked the other records")

    @plant("s25-settlement-unbounded")
    def run(scratch):
        replace_once(scratch / "S25Core/Lifecycle.lean", "(j.proposals.filter present).map Proposal.id }",
                     "(j.proposals.filter present).map Proposal.id ++ j.settlements }")
        s25_partial_failure(scratch, "--handoff-unit",
                            "node-test: S25 repeated settlements grew the presence record")

    @plant("s25-export-any-rejection")
    def run(scratch):
        for before, after in (
            ("let below := verdict == .belowFee &&", "let below := verdict != .accepted &&"),
            ("if accepted == some .belowFee then operatorFor", "if accepted != some .accepted then operatorFor"),
            ("operator.isSome && accepted == some .belowFee", "operator.isSome && accepted != some .accepted"),
        ):
            replace_once(scratch / "Node/S25/Assembly.lean", before, after)
        s25_partial_failure(scratch, "--handoff-unit",
                            "node-test: S25 Escape rejected for another reason became a CPFP export")

    @plant("s25-partial-envelope-unwiped")
    def run(scratch):
        # The plant keeps the bytes, so that no later allocation can write over them before the scan.
        path = scratch / "Node/S25/Partial.lean"
        replace_once(path, "private def withEnvelope (key",
                     "initialize retainedEnvelope : IO.Ref (Option ByteArray) ← IO.mkRef none\n\n"
                     "private def withEnvelope (key")
        replace_once(path, "        Secret.withBytes envelope send",
                     "        retainedEnvelope.set (some envelope)\n        send envelope")
        s25_partial_failure(scratch, "--partial-dispatch-heap", "S25 partial dispatch heap retained outer envelope")


    @plant("s25-sign-pin-unwiped")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean",
                     "(fun owner => service.signJob owner body responded) body.wipe",
                     "(fun owner => service.signJob owner body responded) (pure ())")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--pin-heap"), scratch,
                       "S25 ingress heap retained PIN", exact=True)

    @plant("s25-canonical-relay-boxed")
    def run(scratch):
        # `==` on two byte arrays compares them in place since Lean 4.31.0. Their `data` is a boxed copy,
        # which is what `==` made before.
        replace_once(scratch / "Node/Framing.lean", "if Secret.equalBytes canonical raw then",
                     "if canonical.data == raw.data then")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--boxed-heap"), scratch,
                       "S25 ingress heap retained boxed PIN", exact=True)

    @plant("s25-channel-envelope-unwiped")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean", "| .body bytes => Secret.withBytes bytes fun bytes => do",
                     "| .body bytes => do")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--unit"), scratch,
                       "node-test: S25 channel raw envelope was not wiped", exact=True)

    @plant("s25-channel-poison-precedence")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean",
                     "if let some reply := channelPoisonReply (← service.shared.latches).poisoned then return reply\n  let job ←",
                     "if (← service.shared.latches).poisoned then return Channel.limited 1\n  let job ←")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--unit"), scratch,
                       "node-test: S25 channel poison lost to saturation or body read", exact=True)

    @plant("s25-carrier-ignores-ruling-owner")
    def run(scratch):
        replace_once(scratch / "S25Core/Carrier.lean", "    if i.ruling then return .busy\n",
                     "    if i.ruling then return .quiet\n")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--unit"), scratch,
                       "node-test: S25 Carrier changed a live ruling owner", exact=True)

    @plant("s25-history-one-pin")
    def run(scratch):
        replace_once(scratch / "Node/S25State.lean",
                     "  shared.guard.publishHistory (charged.level shared.config.limits).toUInt64",
                     "  unless state.intents.any (·.localDuress) do\n"
                     "    shared.guard.publishHistory (charged.level shared.config.limits).toUInt64")
        s25_partial_failure(scratch, "--unit", "node-test: S25 history level diverged under the two PINs")

    @plant("s25-history-counts-index")
    def run(scratch):
        replace_once(scratch / "Node/S25State.lean", "  let charged := state.retainedHistory.charged",
                     "  let charged := state.replayKeys.foldl (fun acc row => acc.add row.key.indexFootprint)"
                     " state.retainedHistory.charged")
        s25_partial_failure(scratch, "--unit", "node-test: S25 history level counted the replay index")

    @plant("s25-tick-skips-volatile-latch")
    def run(scratch):
        replace_once(scratch / "Node/S25State.lean",
                     "guard.publishDeadline (deadlineDue state raw) raw.seconds",
                     "guard.publishDeadline (deadlineDue state raw && false) raw.seconds")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((".lake/build/bin/node-test", "s25-state"), scratch,
                       "node-test: S25 volatile latch was absent during persistence", exact=True)

    @plant("s25-poison-unfreezes-heartbeat")
    def run(scratch):
        replace_once(scratch / "Node/Poison.lean",
                     "(state.deadlineTick env).lastDeadlineTick",
                     "(({ state with poisoned := false } : S25.NodeState).deadlineTick env).lastDeadlineTick")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((".lake/build/bin/node-test", "s25-state"), scratch,
                       "node-test: S25 poisoned health heartbeat advanced", exact=True)

    @plant("s25-native-heartbeat-bucket")
    def run(scratch):
        replace_once(scratch / "c/node.c", "unsigned long long next_tick = (wall / 10 + 1) << 3;",
                     "unsigned long long next_tick = (wall / 10) << 3;")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((".lake/build/bin/node-test", "s25-state"), scratch,
                       "node-test: S25 heartbeat bucket differs from the core tick", exact=True)

    @plant("s25-detached-permit-leak")
    def run(scratch):
        replace_once(scratch / "Node/S25State.lean", "finally owner.release",
                     "finally pure ()")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((".lake/build/bin/node-test", "s25-state"), scratch,
                       "node-test: S25 detached Spend permit leaked on error", exact=True)

    @plant("revision-five-relay-compared-after-wipe")
    def run(scratch):
        replace_once(scratch / "Node/Framing.lean",
                     "  if Secret.equalBytes canonical raw then\n    Secret.wipe canonical\n    return true\n"
                     "  Secret.wipe canonical\n  return false",
                     "  Secret.wipe canonical\n  return Secret.equalBytes canonical raw")
        command(("lake", "build", "node-test", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-IB", "tests/revision_five.py"), scratch,
                       "exact revision-5 Relay did not decode")

    def plant_latch_overwrite(scratch):
        replace_once(scratch / "c/node.c", "LEAN_EXPORT uint8_t btc_policy_node_guard_heartbeat",
                     "LEAN_EXPORT uint8_t fixture_overwrite(b_lean_obj_arg state, uint8_t locked)\n"
                     "{\n"
                     "    guard_cell *cell = lean_get_external_data(state);\n"
                     "    if (locked) atomic_fetch_or(cell, GUARD_LOCKED);\n"
                     "    else atomic_fetch_and(cell, ~(unsigned long long)GUARD_LOCKED);\n"
                     "    return 0;\n"
                     "}\n\nLEAN_EXPORT uint8_t btc_policy_node_guard_heartbeat")
        replace_once(scratch / "Node/Poison.lean", "end Node.Poison",
                     '@[extern "fixture_overwrite"]\n'
                     "private opaque overwriteCell (cell : @& Cell) (locked : Bool) : BaseIO Bool := pure false\n\n"
                     "def State.overwrite (state : State) (locked : Bool) : BaseIO Unit := do\n"
                     "  let _ ← overwriteCell state.cell locked\n\nend Node.Poison")

    @plant("connection-cap-exceeded")
    def run(scratch):
        replace_once(scratch / "Node/Server.lean", "{ common := maxConnections }", "{ common := maxConnections + 1 }")
        command(("lake", "build", "btc-policy-node"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/lifecycle.py", "--only", "connection-limits"),
                       scratch, "connection 129 was admitted")

    @plant("sign-body-unbounded")
    def run(scratch):
        replace_once(scratch / "Node/Server.lean", "    socket.arm\n    match ← readBody",
                     "    match socket with\n    | .tls link => discard (link.arm 60000)\n    | .plain _ => pure ()\n"
                     "    match ← readBody")
        command(("lake", "build", "btc-policy-node"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/lifecycle.py", "--only", "connection-limits"),
                       scratch, "no timeout on a stalled body")

    @plant("query-ignored-everywhere")
    def run(scratch):
        replace_once(scratch / "Node/Http.lean", '    if !prefixed bytes start stop "/events?" then ("/", 0)\n',
                     '    if prefixed bytes start stop "/healthz?" then ("/healthz", 0)\n'
                     '    else if !prefixed bytes start stop "/events?" then ("/", 0)\n')
        command(("lake", "build", "btc-policy-node"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/lifecycle.py", "--only", "installed"), scratch,
                       "route or method refusal")

    @plant("read-body-bounded")
    def run(scratch):
        replace_once(scratch / "Node/Server.lean", 'if request.method == "GET" then Secret.wipe frame.tail',
                     'if request.method == "GET" && request.length > bound then return .error 413 "request too large"')
        command(("lake", "build", "btc-policy-node"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/lifecycle.py", "--only", "connection-limits"), scratch,
                       "a read with a body over 1 MiB was not answered once and closed")

    for name, original, mutant, role, case in (
            ("request-witness-script-unmatched", "spanMatches bytes entry.value keys.witnessScript do", "true do",
             "refresh", "script-empty"),
            ("request-finalized-input-admitted", "    | 7 | 8 => throw .framing\n", "    | 7 | 8 => pure ()\n",
             "refresh", "scriptsig-empty"),
            ("request-output-derivation-unchecked", "      unless entry.keyData.size == 33 && entry.value.size ≥ 4 && entry.value.size % 4 == 0 do\n",
             "      if false then\n", "refresh", "value-3")):
        @plant(name)
        def run(scratch, original=original, mutant=mutant, role=role, case=case):
            replace_once(scratch / "Node/Request.lean", original, mutant)
            command(("lake", "build", "node-test"), scratch)
            expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--unit"), scratch,
                           f"S25 a refused input field was decoded: {role} {case}")

    @plant("receive-head-unwiped")
    def run(scratch):
        replace_once(scratch / "Node/Server.lean", "finally Secret.wipe head", "finally pure ()")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/lifecycle.py", "--only", "heap"),
                       scratch, "header text")

    @plant("receive-chunk-unwiped")
    def run(scratch):
        replace_once(scratch / "Node/Server.lean",
                     "for chunk in ← chunks.get do Secret.wipe chunk\n\n/-- Each positive",
                     "pure ()\n\n/-- Each positive")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/lifecycle.py", "--only", "heap"),
                       scratch, "unframed header buffer")

    @plant("surfaces-health-arm")
    def run(scratch):
        replace_once(scratch / "Node/Health.lean", '("locked_down", toJson locked)', '("locked_down", toJson false)')
        command(("lake", "build", "node-test"), scratch)
        expect_failure((".lake/build/bin/node-test", "s25-state"), scratch, "S25 poisoned health heartbeat advanced")

    @plant("surfaces-pending-queue")
    def run(scratch):
        replace_once(scratch / "Node/S25/Http.lean", "  unless admitted do\n",
                     "  if !admitted then\n    while ← reads.pendingActive.atomically get do IO.sleep 1\n"
                     "  unless true do\n")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((".lake/build/bin/node-test", "s25-state"), scratch, "S25 pending admitted a second snapshot")

    @plant("key-scalar-reduced")
    def run(scratch):
        anchor = "                if (secp256k1_ec_seckey_verify(secp256k1_context_static, key->scalar)) {"
        reduction = """                static const unsigned char order[32] = {
                    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
                    0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b,
                    0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41
                };
                if (memcmp(key->scalar, order, sizeof(order)) >= 0) {
                    int borrow = 0;
                    for (int i = 31; i >= 0; --i) {
                        int delta = key->scalar[i] - order[i] - borrow;
                        key->scalar[i] = (unsigned char)delta;
                        borrow = delta < 0;
                    }
                }
"""
        replace_once(scratch / "c/node.c", anchor, reduction + anchor)
        command(("lake", "build", "node-test"), scratch)
        expect_failure(scalar_boundary_command(), scratch, "scalar maximum: expected refusal", exact=True)

    @plant("key-load-shared")
    def run(scratch):
        replace_once(scratch / "c/node.c", "bool sole = holders == 1 || holders == -1;", "bool sole = holders != 0;")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((".lake/build/bin/node-test", "config-wipes"), scratch,
                       "node-test: a key was loaded from bytes with another holder", exact=True)

    @plant("wipe-constant-admitted")
    def run(scratch):
        replace_once(scratch / "c/node.c", "    if (program_constant(bytes))\n        return lean_box(0);\n", "")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(scalar_boundary_command(), scratch, "wiped constant: (0, 'refused true, kept false\\n', "
                       "'a wipe reached a constant of the program\\n')", exact=True)

    @plant("wipe-constant-unseen")
    def run(scratch):
        replace_once(scratch / "Tests/NodeTest/Config.lean", "def wipes : IO UInt32 := do\n",
                     "def wipes : IO UInt32 := do\n  Node.Secret.wipe \"public constant\".toUTF8\n")
        command(("lake", "build", "node-test"), scratch)
        expect_gate_error(lambda: command((".lake/build/bin/node-test", "config-wipes"), scratch), CONSTANT_WIPE)

    @plant("key-draw-unwiped")
    def run(scratch):
        replace_once(scratch / "Node/Keys.lean", "    match ← Secret.loadKey scalar with",
                     "    match ← Secret.loadKey (scalar.extract 0 scalar.size) with")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(("unshare", "--user", "--map-root-user", *key_heap_command(), "--guardian"), scratch,
                       "key heap: the parent secret outlived the bundle", exact=True)

    @plant("guardian-parent-outlives-bundle")
    def run(scratch):
        replace_once(scratch / "c/node.c", "        signature_copy(job->key, key->scalar, sizeof(key->scalar));\n"
                     "        signature_copy(job->digest, lean_sarray_cptr(tweak), sizeof(job->digest));",
                     "        static unsigned char kept[2][32];\n        static unsigned steps;\n"
                     "        signature_copy(kept[steps++ % 2], key->scalar, sizeof(key->scalar));\n"
                     "        signature_copy(job->key, key->scalar, sizeof(key->scalar));\n"
                     "        signature_copy(job->digest, lean_sarray_cptr(tweak), sizeof(job->digest));")
        command(("lake", "build", "node-test"), scratch)
        # The ceremony's own scan runs first, and sees the same bytes.
        expect_failure(("unshare", "--user", "--map-root-user", *key_heap_command(), "--guardian"), scratch,
                       "key heap: the parent secret outlived the bundle", exact=True)

    @plant("guardian-wrong-child")
    def run(scratch):
        replace_once(scratch / "Node/Keys.lean", "serializeChildNumber 0)", "serializeChildNumber 1)")
        command(("lake", "build", "node-test"), scratch)
        with TemporaryDirectory(prefix="node-kdf-", dir=scratch / ".lake") as folder:
            expect_failure(kdf_vector_command(folder), scratch, "WIR-33: a native public key differs", exact=True)

    @plant("ceremony-pins-unwiped")
    def run(scratch):
        path = scratch / "Node/Guardian.lean"
        replace_once(path, "private def prepare (held", "initialize retainedPin : IO.Ref (Option ByteArray) ← IO.mkRef none\n\n"
                     "private def prepare (held")
        replace_once(path, "      normal.wipe; duress.wipe",
                     "      let _ ← normal.withView (α := Unit) fun bytes => do\n"
                     "        let copy := bytes.copySlice 0 (Secret.buffer bytes.size) 0 bytes.size\n"
                     "        retainedPin.set (some copy)\n"
                     "      normal.wipe; duress.wipe")
        command(("lake", "build", "btc-policy-node"), scratch)
        expect_failure((*key_probe("btc-policy-node"), "--prepare"),
                       scratch, "key heap: a PIN remains after preparation", exact=True)

    @plant("guardian-signing-copy-unlocked")
    def run(scratch):
        replace_once(scratch / "c/node.c", "    memcpy(key->message, signing->scalar, sizeof(signing->scalar));",
                     "    static unsigned char retained[32];\n"
                     "    signature_copy(retained, signing->scalar, sizeof(retained));\n"
                     "    memcpy(key->message, signing->scalar, sizeof(signing->scalar));")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((*key_probe("node-test"), "--guardian"), scratch,
                       "key heap: after the bundle, outside key mappings ['signing key']")

    def unpinned_setup(scratch, binary):
        replace_once(scratch / "c/node.c",
                     "    if (mlock(buffer, size) != 0) {\n        munmap(buffer, size);\n        return NULL;\n"
                     "    }\n    (void)madvise(", "    (void)madvise(")
        command(("lake", "build", binary), scratch)

    @plant("setup-header-unlocked")
    def run(scratch):
        unpinned_setup(scratch, "btc-policy-node")
        expect_failure((sys.executable, "-I", "tests/node/setup_checks.py", "--only", "real"), scratch,
                       "setup read a malformed header byte into ordinary memory")

    @plant("setup-header-unwiped")
    def run(scratch):
        replace_once(scratch / "Node/Guardian.lean", "  finally head.wipe\n", "  finally pure ()\n")
        replace_once(scratch / "c/node.c", "buffer->m_capacity;\n    WIPE(buffer, size);\n", "buffer->m_capacity;\n")
        command(("lake", "build", "btc-policy-node"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/setup_checks.py", "--only", "real"), scratch,
                       "setup gave back the memory of a header that was malformed: locked kept")

    @plant("setup-operator-pin-unlocked")
    def run(scratch):
        unpinned_setup(scratch, "btc-policy-operator")
        expect_failure((*key_probe("btc-policy-operator"), "--coordinator-live"), scratch,
                       "key heap: live coordinator PINs are not exclusively in locked mappings", exact=True)

    @plant("locked-buffer-dumped")
    def run(scratch):
        replace_once(scratch / "c/node.c", "    (void)madvise(buffer, size, MADV_DONTDUMP);\n    lean_set", "    lean_set")
        command(("lake", "build", "btc-policy-operator"), scratch)
        expect_failure((*key_probe("btc-policy-operator"), "--coordinator-live"), scratch,
                       "key heap: live coordinator PINs are not exclusively in locked mappings", exact=True)

    @plant("setup-guardian-pin-unlocked")
    def run(scratch):
        unpinned_setup(scratch, "btc-policy-node")
        expect_failure((*key_probe("btc-policy-node"), "--guardian-live"), scratch,
                       "key heap: live guardian PINs are not exclusively in locked mappings", exact=True)

    @plant("guardian-clone-accepted")
    def run(scratch):
        replace_once(scratch / "Node/Guardian.lean",
                     "manifest.nodes.toList.filter (·.signingPubkey == signing)",
                     "manifest.nodes.toList.filter (·.signingPubkey == signing) ++ "
                     "(if manifest.nodes.any (·.signingPubkey == signing) then [] else manifest.nodes.toList.take 1)")
        replace_once(scratch / "Node/Guardian.lean",
                     "unless own.channelPubkey == hexEncode channelPublic && own.endpoints.toList == host.endpoints do",
                     "unless own.signingPubkey != signing || (own.channelPubkey == hexEncode channelPublic && "
                     "own.endpoints.toList == host.endpoints) do")
        command(("lake", "build", "btc-policy-node", "node-test"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/setup_checks.py", "--only", "real"), scratch,
                       "setup endorse returned HTTP 200, expected 422")

    @plant("config-accepts-revision-four")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean", "  check (version == Encoding.wireRevision) .version\n",
                     "  check (version == Encoding.wireRevision || version == 4) .version\n")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(node_config_command(scratch / ".lake/config-evidence"), scratch,
                       "config revision-four: expected 17 unsupported protocol version (expected 5), got 115 "
                       "sealed public manifest refused: revision:unsupported", exact=True)

    @plant("s25-relay-outside-fence")
    def run(scratch):
        replace_once(scratch / "Node/S25/Runtime.lean", "fence (link := some link)).run",
                     "Http.WriteFence.allow (link := some link)).run")
        s25_partial_failure(scratch, "--relay-poison", "S25 poisoned relay wrote socket bytes")

    @plant("s25-relay-drops-busy-peer")
    def run(scratch):
        replace_once(scratch / "Node/S25/Runtime.lean", "| .limited seconds => .busy seconds",
                     "| .limited _ => .taken")
        s25_partial_failure(scratch, "--relay-busy", "S25 relay did not send again to a busy peer")

    @plant("s25-partial-first-endpoint-only")
    def run(scratch):
        replace_once(scratch / "Node/S25/Runtime.lean", "    | some .transport => continue\n",
                     "    | some .transport => return .unreachable\n")
        s25_partial_failure(scratch, "--partial-failover", "S25 partial did not fail over to its next pinned endpoint")

    @plant("s25-partial-send-past-deadline")
    def run(scratch):
        replace_once(scratch / "Node/S25/Runtime.lean", "(min limits.perSendDeadline (deadline - wall + 1))",
                     "limits.perSendDeadline")
        s25_partial_failure(scratch, "--partial-failover", "S25 partial send outlasted the time left before its deadline")

    @plant("s25-partial-ignores-retry-interval")
    def run(scratch):
        replace_once(scratch / "Node/S25/Runtime.lean", "| some (.limited seconds) => return .busy seconds",
                     "| some (.limited _) => return .busy 1")
        s25_partial_failure(scratch, "--partial-limited", "S25 partial retried before the interval its peer asked for")

    @plant("s25-relay-ignores-retry-interval")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean", "| .busy seconds => some { wait with due := due seconds }",
                     "| .busy _ => some { wait with due := due 1 }")
        s25_partial_failure(scratch, "--relay-busy", "S25 relay retried before the interval its peer asked for")

    @plant("s25-relay-resend-unwiped")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean", "    Secret.wipe payload\n    try release worker finally finish\n",
                     "    try release worker finally finish\n")
        s25_partial_failure(scratch, "--relay-busy", "S25 relay kept its re-send copy after delivery")

    @plant("s25-relay-drops-unreachable")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean",
                     "| .unreachable =>\n"
                     "    let seconds := match wait.failures with\n"
                     "      | 0 => 1\n"
                     "      | 1 => 2\n"
                     "      | 2 => 5\n"
                     "      | 3 => 10\n"
                     "      | _ => 30\n"
                     "    some { wait with due := due seconds, failures := min (wait.failures + 1) 4 }",
                     "| .unreachable => none")
        s25_partial_failure(scratch, "--relay-recover", "S25 relay did not retry an unavailable initial connection")

    @plant("s25-relay-retry-skips-expiry")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean", "if wall > row.deadline then pure .refused else",
                     "if wall > row.deadline then pure .unreachable else")
        replace_once(scratch / "Node/S25/Ingress.lean", "if halted || row.deadline < after then none else",
                     "if halted then none else")
        s25_partial_failure(scratch, "--relay-expire", "node-test: S25 unreachable relay retained its expired reservation")

    @plant("s25-relay-delays-unreached-peer")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean",
                     "row.recipients.map fun peer => { id := peer, due := now : RelayPeer }",
                     "row.recipients.zipIdx.map fun (peer, index) => { id := peer, due := now + 3000 * index : RelayPeer }")
        s25_partial_failure(scratch, "--relay-silent", "S25 silent peer delayed another peer's Carrier")

    @plant("s25-relay-ignores-reply-deadline")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean",
                     "    queued.set (← service.propagate owner body result claim.finish responded)\n",
                     "    queued.set (← service.propagate owner body result claim.finish responded)\n"
                     "    while !(← service.resends.atomically get).rows.isEmpty do IO.sleep 50\n")
        s25_partial_failure(scratch, "--relay-silent", "node-test: S25 silent peer outlasted the /sign response deadline")

    @plant("s25-relay-worker-per-carrier")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean", ".filter (!queue.workers.contains ·)", "")
        s25_partial_failure(scratch, "--unit", "node-test: S25 Carrier re-sends used more than one worker per peer")

    @plant("s25-carrier-answers-during-ruling")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean", "let finished ← settled row.done holdBy",
                     "let finished ← settled row.done 0")
        s25_partial_failure(scratch, "--unit", "node-test: S25 Carrier was answered while its owner ruled")

    @plant("s25-backoff-before-relay")
    def run(scratch):
        ingress = scratch / "Node/S25/Ingress.lean"
        replace_once(ingress, "      delay service.shared.clock pause (some holdBy)\n", "")
        replace_once(ingress, "      queued.set (← service.propagate owner body finished claim.finish)\n",
                     "      delay service.shared.clock pause\n"
                     "      queued.set (← service.propagate owner body finished claim.finish)\n")
        s25_partial_failure(scratch, "--unit", "node-test: S25 wrong PIN kept its Carrier for the back-off")

    @plant("s25-unrelayed-carrier-waits")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean", "if ← queued.get then let _ ← settled claim.done holdBy",
                     "let _ ← settled claim.done holdBy")
        s25_partial_failure(scratch, "--unit", "node-test: S25 a Carrier that nothing relays held its sender "
                            "for the whole window")

    @plant("s25-backoff-uncapped")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean", "pause (some holdBy)", "pause")
        s25_partial_failure(scratch, "--unit", "node-test: S25 wrong PIN held its sender past the send deadline")

    @plant("refresh-held-by-arm")
    def run(scratch):
        replace_once(scratch / "S25Core/State.lean", "now ≤ p.expiry) || !s.inFlightTokens.isEmpty",
                     "now ≤ p.expiry) || !s.inFlightTokens.isEmpty || s.armed")
        s25_partial_failure(scratch, "--unit", "node-test: S25 Refresh after a Spend, settled false, Duress PIN: armed in time true, "
                            'released false, answered {"refusal":{"check":"refresh_subordination",'
                            '"code":"REFRESH_SUBORDINATED","detail":"validation failed"}}')

    @plant("compact-size-longer")
    def run(scratch):
        replace_once(scratch / "Verifier/Transaction.lean", "    if n < 253 then fail else pure n", "    pure n")
        s25_partial_failure(scratch, "--unit", "node-test: S25 a refused input field was decoded: refresh long-key")

    @plant("s25-carrier-holds-every-copy")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean", "if row.waiting.contains peer then (.answer, queue) else",
                     "if false then (.answer, queue) else")
        s25_partial_failure(scratch, "--unit", "node-test: S25 second copy from one peer was held as well")

    @plant("s25-relay-unmarked-at-first-write")
    def run(scratch):
        replace_once(scratch / "Node/S25State.lean",
                     "if submitted.isSome then shared.write (markRelayedStep shared.config row state).state",
                     "if false then shared.write (markRelayedStep shared.config row state).state")
        s25_partial_failure(scratch, "--unit", "node-test: S25 held Carrier was not counted once the relay began")

    @plant("signature-bound-widened")
    def run(scratch):
        replace_once(scratch / "Node/Request.lean", "fun _ => 72) 72 + 3) / 4", "fun _ => 72) 73 + 3) / 4")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((".lake/build/bin/node-test", "s25-state"), scratch,
                       "node-test: S25 a guardian and the composer bound a size differently", exact=True)

    @plant("signature-bound-reads-user")
    def run(scratch):
        replace_once(scratch / "Node/Request.lean", "(weight (users.map fun _ => 72) 72 + 3) / 4", "(weight users 72 + 3) / 4")
        command(("lake", "build", "btc-policy-node"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/lifecycle.py", "--only", "installed"), scratch,
                       "lifecycle: a full Refresh batch at the fee cap was refused", exact=True)

    @plant("pin-budget-correct-resets")
    def run(scratch):
        replace_once(scratch / "Node/Budget.lean", "let failures := if record then now :: failures else failures",
                     "let failures := if record then now :: failures else []")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((".lake/build/bin/node-test", "s25-state"), scratch,
                       "node-test: S25 correct PIN reset the PIN attempt budget", exact=True)

    @plant("pin-budget-forgets-failures")
    def run(scratch):
        replace_once(scratch / "Node/Budget.lean", "state.failures.filter (fun seen => now ≤ seen + cfg.window)",
                     "state.failures.filter (fun _ => false)")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((".lake/build/bin/node-test", "s25-state"), scratch,
                       "node-test: S25 PIN budget did not lock out at the attempt limit", exact=True)

    @plant("coordinator-signature-unverified")
    def run(scratch):
        replace_once(scratch / "Node/Request.lean", "      | .invalidSignature => return (.invalidSignature, none)",
                     "      | .invalidSignature => return (.valid, none)")
        command(("lake", "build", "btc-policy-node", "node-test"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/lifecycle.py", "--only", "installed"), scratch,
                       "lifecycle: coordinator signature over another request was admitted", exact=True)

    @plant("s25-watched-counts-mempool-spends")
    def run(scratch):
        replace_once(scratch / "Node/S25/Runtime.lean",
                     "    let some output := (live.get? (pointOf fact.point)).join | return none\n",
                     "    let some output := (live.get? (pointOf fact.point)).join | return some fact\n")
        s25_partial_failure(scratch, "--handoff-unit=watched-coverage",
                            "node-test: S25 Escape coverage counted a vault coin spent in the mempool")

    @plant("s25-watched-omits-authorized-outputs")
    def run(scratch):
        replace_once(scratch / "Node/S25/Runtime.lean", " ++ (← made.mapM (unspent false))", "")
        s25_partial_failure(scratch, "--handoff-unit=watched-coverage",
                            "node-test: S25 Escape coverage omitted an authorized mempool vault output")

    @plant("s25-settlement-needs-proposal")
    def run(scratch):
        replace_once(scratch / "Node/S25/Runtime.lean", "  rt.settleMempool worker\n", "")
        s25_partial_failure(scratch, "--handoff-unit=release-settlement",
                            "node-test: S25 release pass missed a checked mempool conflict without a proposal")

    @plant("s25-watch-unlinked-range")
    def run(scratch):
        replace_once(scratch / "Node/S25/Runtime.lean", "      unless data.block.prev == parent do throw .stale\n", "")
        s25_partial_failure(scratch, "--handoff-unit=watch-return",
                            "node-test: S25 watch kept a pass over a fork from below the cursor")

    @plant("config-retired-pin-table")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean", '  unless doc.pinSlots.isEmpty do throw (.retiredKey "pin_slots")\n',
                     "")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(node_config_command(scratch / ".lake/config-evidence"), scratch,
                       "config pin-slots-table: expected 138 configuration holds the retired key pin_slots: "
                       "the guardian keeps its keys and PIN slots in memory, got 149 "
                       "configuration is not the canonical text for this vault", exact=True)

    @plant("config-pin-role-unchecked")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean", "  let single := (role.toUInt16 + 1).toUInt8 &&& ((((role >>> 1).toUInt16 - 1) >>> 8).toUInt8)\n",
                     "  let single := ((role &&& 1).toUInt16 + 1).toUInt8\n")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(node_config_command(scratch / ".lake/config-evidence"), scratch,
                       "node-test: PIN slot class differs: pin-role-mask expected invalid, got normal", exact=True)

    @plant("config-pin-first-match-returns")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean", "    let reading ← slot.read pin phase\n",
                     "    if any != 0 then break\n    let reading ← slot.read pin phase\n")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(node_config_command(scratch / ".lake/config-evidence"), scratch,
                       "node-test: PIN check did not run Argon2id on both slots: accepted", exact=True)

    config = lambda scratch: node_config_command(scratch / ".lake/config-evidence")
    installed = lambda _: (sys.executable, "-I", "tests/node/lifecycle.py", "--only", "installed")
    chain = lambda _: (".lake/build/bin/node-test", "chain")
    watched = lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-unit=watched-coverage")
    returned = lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-unit=watch-return")
    genesis = lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-unit=watch-passes")
    started = lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-unit=watch-start")
    ancestry = lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-unit=ancestry")
    replacement = lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-unit=replacement")
    delivery = lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-unit=delivery")
    release = lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-unit=release")
    escape = lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-unit=escape")
    last = lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-unit=exports-last")
    decision = lambda _: (sys.executable, "-I", "tools/s25_gate.py", "--equal-work")
    for name, path, before, after, test, diagnostic in (
        ("config-double-match-normal", "Node/Config.lean", "((single &&& ~~~both) ||| (2 &&& both)) &&& any",
         "(single ||| (both &&& 0)) &&& any", config,
         "PIN slot class differs: pin-double-normal expected duress, got normal"),
        ("pin-slots-unlocked", "c/node.c", "    if (mlock(slots, sizeof(*slots)) != 0) {", "    if (false) {",
         lambda _: (*key_heap_command(), "--slots"), "key heap: a PIN slot verifier is outside locked memory"),
        ("ceremony-weak-cost-silent", "Node/Guardian.lean", "          if host.weak then IO.eprintln weakCostWarning\n", "",
         lambda _: (sys.executable, "-I", "tests/node/setup_checks.py", "--only", "real"),
         "weak PIN digest cost was not announced"),
        ("start-with-other-unsealed-values", "Node/Guardian.lean",
         '  unless check == endorsed.digest do reject "check" "configuration digest differs from the last endorsement"\n', "",
         lambda _: (sys.executable, "-I", "tests/node/setup_checks.py", "--only", "real"),
         "setup prepare returned HTTP 200, expected 422"),
        ("endorse-credential-accepted", "Node/Config.lean",
         '  fields table ["recipient", "endpoint", "tls_pubkey_hex"]',
         '  fields table ["recipient", "endpoint", "tls_pubkey_hex", "credential_hex"]',
         config, "config escape-operator-credential: expected 14"),
        ("template-operator-unpinned", "Node/Config.lean",
         "check (tlsKey.isSome == (form == .routable)) .operatorTlsKey", "pure ()",
         config, "config escape-operator-remote-unpinned: expected 119"),
        ("events-wait-on-sign-lock", "Node/S25/Http.lean", "  let (alerts, alertCursor) ← reads.shared.alerts\n",
         "  discard <| (do IO.wait (← Locks.spawn fun worker => reads.shared.snapshot worker) : IO _).toBaseIO\n"
         "  let (alerts, alertCursor) ← reads.shared.alerts\n",
         lambda _: (".lake/build/bin/node-test", "s25-state"),
         "node-test: S25 events waited on the sign lock while it was held"),
        ("wallet-probe-reported-serving", "Node/Guardian.lean",
         "    shared.setWalletServing notice (return (← shared.latches).poisoned)\n",
         "    (fun _ => pure ()) notice (return (← shared.latches).poisoned)\n  shared.setWalletServing true\n",
         installed, "lifecycle: the node advertised a vault wallet after only a write probe"),
        ("wallet-down-reports-serving", "Node/S25/VaultCache.lean",
         "with proved := none })\n    h.serving false\n", "with proved := none })\n    h.serving true\n",
         chain, "node-test: a lagging wallet served"),
        ("long-operation-window-fixed", "Node/Supervisor.lean", "limits.stall * 2 ^ pace.stalls", "limits.stall",
         chain, "node-test: the stall window did not hold or double"),
        ("vault-scan-needs-its-tip", "Node/S25/VaultCache.lean", "return (← VaultWallet.active h.client found.anchor, ",
         "return ((← Backend.tip h.client) == found.anchor, ",
         chain, "node-test: a scan behind the tip did not seed the wallet"),
        ("vault-older-scan-replaces", "Node/S25/VaultCache.lean", "unless further do h.publish", "if further || !further then h.publish",
         chain, "node-test: an older scan replaced a further cache"),
        ("vault-repair-moves-cache", "Node/S25/VaultCache.lean",
         "{ · with latched := true, replace := true, seed := none })\n    down", "{ · with latched := true, seed := none })\n    down",
         chain, "node-test: the held cache moved during a repair"),
        ("vault-undo-in-forward-order", "Node/S25/VaultCache.lean", "for entry in data.entries.reverse do", "for entry in data.entries do",
         chain, "node-test: undone blocks left another inventory: 1"),
        ("vault-undo-keeps-coin-spent", "Node/S25/VaultCache.lean",
         "        if spend.value.script == script then coins := ⟨spend.prev, spend.value.amount, spend.height⟩ :: coins\n",
         "        if spend.value.script == script then coins := coins\n",
         chain, "node-test: undone blocks left another inventory: 1"),
        ("vault-undo-unproved-served", "Node/S25/VaultCache.lean",
         "  unless ← VaultWallet.active c last do throw .stale\n  return ⟨last, coins⟩\n", "  return ⟨last, coins⟩\n",
         chain, "node-test: a disconnected state was served after a replaced common block"),
        ("vault-replaced-scan-dropped", "Node/S25/VaultCache.lean",
         "(.rpc (-5)) => h.replaced.modify fun _ => none\n  | .error _ => return\n", "(.rpc (-5)) | .error _ => h.replaced.modify fun _ => none\n",
         chain, "node-test: the repair was not tried again after an unanswered read below a replaced scan"),
        ("vault-replaced-scan-first", "Node/S25/VaultCache.lean",
         "    let some held ← h.cache.get\n      | h.recover tip\n        if (← h.cache.get).isSome then continue\n        h.startScan\n",
         "    h.recover tip\n    let some held ← h.cache.get\n      | h.startScan\n",
         chain, "node-test: a replaced scan was repaired beside a current cache"),
        ("wallet-first-build-scans", "Node/S25/VaultCache.lean", "{ flow with waits := flow.seed.isNone }", "{ flow with wanted := flow.seed.isNone }",
         chain, "node-test: a first build asked for a scan"),
        ("vault-undo-unbounded", "Node/S25/VaultCache.lean", "def undoLimit : Nat := 100", "def undoLimit : Nat := 1000",
         chain, "node-test: more than 100 blocks were undone"),
        ("vault-escape-reads-behind-tip", "Node/S25/Runtime.lean", "  unless cache.anchor == tip do throw .stale\n", "",
         watched, "node-test: S25 Escape read served a cache behind the tip"),
        ("wallet-range-unbounded", "Node/S25/VaultWallet.lean", "def rangeLimit : Nat := 144", "def rangeLimit : Nat := 1440",
         chain, "node-test: history ranges [["),
        ("wallet-checkpoint-unrecorded", "Node/S25/VaultWallet.lean",
         "    plan := plan.advance ⟨last, id⟩\n    w.record plan\n", "    plan := plan.advance ⟨last, id⟩\n",
         chain, "node-test: history ranges [["),
        ("wallet-import-first-tip", "Node/S25/VaultWallet.lean",
         "    if plan.proved.head? == before then throw .stale\n", "    break\n",
         chain, "node-test: a coin spent during the import: the cache is not the vault at the tip"),
        ("s25-watch-pass-unbounded", "Node/S25/Runtime.lean", "def watchLimit : Nat := 144", "def watchLimit : Nat := 14400",
         genesis, "node-test: S25 watch from genesis took "),
        ("watch-starts-at-genesis", "Node/S25/Runtime.lean", "{ start := tip.height - lookback }", "{ start := 0 }",
         started, "node-test: S25 watch did not start 144 blocks below the tip"),
        ("watch-without-lookback", "Node/S25/Runtime.lean", "def lookback : Nat := 144", "def lookback : Nat := 0",
         started, "node-test: S25 watch did not start 144 blocks below the tip"),
        ("watch-anchors-forgotten", "Node/S25/Runtime.lean", "def anchorLimit : Nat := 101", "def anchorLimit : Nat := 1",
         started, "node-test: S25 watch did not resume above the last block still active"),
        ("watch-reset-above-short-chain", "Node/S25/Runtime.lean", "low := min held.low (tip.height - lookback)", "low := held.low",
         started, "node-test: S25 watch did not start again below a shorter tip"),
        ("view-compares-whole-mempool", "Node/S25/Runtime.lean",
         "  let seen ← S25Backend.bracket rt.client tip collect\n",
         "  let pool := do liftExcept (field (← Rpc.call rt.client \"getrawmempool\" \"false,true\") \"mempool_sequence\" >>= nat)\n"
         "  let before ← pool\n"
         "  let seen ← S25Backend.bracket rt.client tip collect\n"
         "  unless (← pool) == before do throw .stale\n",
         ancestry, "node-test: S25 Escape over authorized unconfirmed parents was refused"),
        ("view-asks-fee-requirement", "Node/S25/Runtime.lean", "  let seen ← S25Backend.bracket",
         "  let _ ← (S25Assembly.standaloneRate rt.client).run\n  let seen ← S25Backend.bracket",
         release, "node-test: S25 release pass asked for a fee requirement that nothing needs"),
        ("view-needs-fee-reading", "Node/S25/Runtime.lean", "  let seen ← S25Backend.bracket",
         "  let _ ← S25Assembly.standaloneRate rt.client\n  let seen ← S25Backend.bracket",
         delivery, "node-test: S25 Escape partial waited for a fee requirement of null"),
        ("request-missing-value-unread", "Node/Request.lean",
         "    missingWitness := (entries.toList.zipIdx.filter (fun (entry, _) => entry.utxo.isNone)).map Prod.snd\n", "",
         lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--unit"),
         "node-test: S25 refused against SPN-26's order: [no-value left 0 replay entries and 1 evaluated pairs: "),
        ("pair-coins-uncompared", "S25Core/Ingress.lean", "!hot.sameCoins escape", "false",
         lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--unit"),
         "node-test: S25 refused against SPN-26's order: [unpaired left 1 replay entries and 1 evaluated pairs: {\"accepted\""),
        ("ruling-binding-undecoded", "S25Core/Ingress.lean", "(s.bindIntent cfg (s.recorded req) {", "(s.bindIntent cfg req {",
         lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--unit"),
         "node-test: S25 pair bound at gate 12: unseen false, refused with another Escape false, accepted false"),
        ("ruling-looked-up-again", "Node/S25/Ingress.lean", "      let env := finishEnv committed reg preflight\n",
         "      let state := state.bindRuling checked owner.token binding auth.signatureTag carrier pin\n"
         "      let env := finishEnv committed reg preflight\n",
         lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--unit"),
         "node-test: S25 pair registered after gate 12 was named: [true]"),
        ("holder-decision-stops-at-mark", "S25Core/Lifecycle.lean",
         "matching.foldl (fun bit i => either bit i.localDuress) false", "matching.any HolderIntent.localDuress",
         decision, "S25 holder decision: S25_pairDuress_spec does not visit every record alike"),
        ("holder-start-reads-marked-only", "S25Core/Lifecycle.lean", "select i.localDuress (least t i.firstSeen) t",
         "if i.localDuress then least t i.firstSeen else t",
         decision, "S25 holder decision: S25_NodeState_computeDeadline_spec__0 does not visit every record alike"),
        ("holder-deadline-branches-on-arm", "S25Core/Lifecycle.lean",
         "select s.armed (greatest (least s.overlayDeadline computed) now) computed",
         "if s.armed then greatest (least s.overlayDeadline computed) now else computed",
         decision, "S25 holder decision: S25_NodeState_holderDecision branches on armed"),
        ("holder-deadline-branches-unnamed", "S25Core/Lifecycle.lean",
         "select s.armed (greatest (least s.overlayDeadline computed) now) computed",
         "if either s.armed false then greatest (least s.overlayDeadline computed) now else computed",
         decision, "S25 holder decision: S25_NodeState_holderDecision branches on an unnamed value"),
        ("export-window-read-once", "Node/S25/Assembly.lean",
         "S25.relayFee rate size) do return none\n  unless ← due do return none\n", "S25.relayFee rate size) do return none\n",
         escape, "node-test: S25 escape operator was contacted after the window closed"),
        ("export-asks-in-turn", "Node/S25/Runtime.lean",
         "{ rt.port with requirement := do\n      exports.set (c :: (← exports.get))\n      return none }", "rt.port",
         last, "node-test: S25 release pass took an export out of turn: [asked, sent, settling]"),
        ("export-after-settlement", "Node/S25/Runtime.lean", "  for c in (← exports.get).reverse do\n",
         "  rt.settleMempool worker\n  for c in (← exports.get).reverse do\n",
         last, "node-test: S25 release pass took an export out of turn: [sent, settling, asked, settling]"),
        ("receipt-lost-in-lockdown", "Node/S25/Ingress.lean", "(latch.locked && !receipt)", "latch.locked",
         lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--partial-unit"),
         "node-test: S25 Lockdown lost a holder: HTTP 200, opened [false, false]"),
        ("late-copy-checked-in-lockdown", "Node/S25/Ingress.lean",
         "  state.intents.any fun i => i.nonceKey == nonce && !i.retired && !i.committed\n",
         "  state.nonceLog.any fun n => n.key == nonce\n",
         lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--partial-unit"),
         "node-test: S25 a late copy of a finished Carrier costs a signature check in Lockdown"),
        ("ruling-refusal-after-lockdown", "Node/S25State.lean", "    let env := { env with committed := some clock }\n", "",
         lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--unit"),
         "node-test: S25 commit hold lost gate 13's decision or charged an expired Spend"),
        ("fee-requirement-in-whole-vbytes", "Node/S25/Assembly.lean", "  return max pool relay\n",
         "  return (max pool relay + 999) / 1000 * 1000\n",
         delivery, "node-test: S25 Escape was delivered wrongly: refused for its fee at the requirement"),
        ("view-collected-once", "Node/S25/Backend.lean", "unless (← collect) == first && (← Backend.tip client) == tip do",
         "let _ ← collect\n  unless (← Backend.tip client) == tip do",
         release, "node-test: S25 Escape was released while a cached coin changed between two collections"),
        ("refresh-grounded-by-mempool", "Node/S25/Backend.lean", "Backend.prevouts client points (mempool := false)", "Backend.prevouts client points",
         replacement, "node-test: S25 Refresh replacement was not grounded on the chain"),
        ("view-ancestor-unproved", "Node/S25/Runtime.lean",
         "  unless ancestryProved seen ancestors ((origins.filter (!·.2)).map (·.1)) do return {}\n", "",
         ancestry, "node-test: S25 Escape was released over an ancestor that is gone"),
        ("view-stale-at-handoff", "Node/S25/Assembly.lean",
         "withEvidence shared worker port proposal.evidence.exact view renew fun", "withEvidence shared worker port proposal.evidence.exact view (pure (some view)) fun",
         release, "node-test: S25 Escape left after a cached coin changed"),
        ("view-ledger-generation-ignored", "Node/S25/Runtime.lean", "view.authorizedCount.all (· == state.retainedHistory.accepted.length)",
         "view.authorizedCount.all (· ≤ state.retainedHistory.accepted.length)",
         release, "node-test: S25 Escape used a view older than an authorization"),
        ("watch-returned-fork-kept", "Node/S25/Runtime.lean", "    if last.height == tip.height && last != tip then throw .stale\n", "",
         returned, "node-test: S25 watch kept a pass over a fork that came back after the tip comparison"),
        ("watch-range-checked-first", "Node/S25/Runtime.lean",
         "    unless ← VaultWallet.active rt.client tip do throw .stale\n    unless ← VaultWallet.active rt.client last do throw .stale\n",
         "    unless ← VaultWallet.active rt.client last do throw .stale\n    unless ← VaultWallet.active rt.client tip do throw .stale\n",
         returned, "node-test: S25 watch kept a pass over a fork that left a range below the tip"),
        ("operator-reply-end-unread", "Node/Http.lean", "    if toEnd then unless (← read 1).isEmpty do throw .framing\n", "",
         lambda _: (".lake/build/bin/node-test", "backend"), "node-test: a reply did not end with its stream"),
        ("wallet-hidden-coin-served", "Node/S25/VaultWallet.lean", "  if open_.any id then throw .stale\n", "",
         chain, "node-test: a coin with an unconfirmed spend: "),
        ("wallet-locked-coin-served", "Node/S25/VaultWallet.lean",
         "  unless (← liftExcept (array (← call c \"listlockunspent\" \"\" h.name))).isEmpty do return .error .locked\n", "",
         chain, "node-test: a locked coin: "),
        ("block-reply-uncut", "Node/Backend.lean", "limit (cut := true)", "limit",
         lambda _: (".lake/build/bin/node-test", "backend"), "node-test: a block reply is read whole"),
        ("thread-shortage-fatal", "c/node.c", "int tries = 600;", "int tries = 0;",
         lambda _: (sys.executable, "-I", "tests/node/lifecycle.py", "--only", "checkpoints"),
         "lifecycle: node exited -6 before expected readiness"),
        ("deadline-takes-task-lock", "Node/Drivers.lean", "    if ← stopped then return false\n",
         "    if (← stopped) || (← (← IO.Promise.new (α := Unit)).isResolved) then return false\n",
         lambda _: (sys.executable, "-I", "tests/node/lifecycle.py", "--only", "checkpoints"),
         "lifecycle: the deadline stood still while a thread could not start"),
        ("deadline-stop-from-promise", "Node/S25/Runtime.lean", "do return (← stopped.get) || (← halted))",
         "do return (← stop.isResolved) || (← halted))",
         lambda _: (sys.executable, "-I", "tests/node/lifecycle.py", "--only", "checkpoints"),
         "lifecycle: the deadline stood still while a thread could not start"),
        ("operator-walk-unlinked", "Operator/Inventory.lean", "    unless parent == anchor.hash do\n",
         "    unless parent == anchor.hash || (← core.holds anchor) do\n",
         chain, "node-test: a block of another branch: "),
        ("operator-walk-charged", "Operator/Inventory.lean", "← { core with meter := none }.walk script", "← core.walk script",
         chain, "node-test: the budget of one bracket did not hold ten large blocks"),
        ("operator-bracket-keeps-charges", "Operator/Inventory.lean", "  if let some meter := core.meter then meter.spent.set {}\n", "",
         chain, "node-test: the budget of one bracket did not hold a bracket after a discarded one"),
        ("operator-walk-root-unchecked", "Node/Backend.lean",
         " && (← merkle (txs.map (·.1))) == fromLE (header.extract 36 68) do", " do",
         chain, "node-test: a missing transaction: "),
        ("operator-unanswered-refuses", "Node/Supervisor.lean", "  | .timeout | .transport | .unavailable | .rpc (-28) => true",
         "  | .timeout | .transport | .rpc (-28) => true",
         chain, "node-test: four unanswered getblock calls: "),
        ("reply-unknown-member-refused", "Node/Wire.lean", "        | none => skipValue 63\n", "        | none => malformed\n",
         lambda _: (sys.executable, "-IB", "tests/s25_ingress.py", "--unit"),
         "node-test: S25 peer reply read differently: 200"),
        ("sign-pin-bound-widened", "Node/Wire.lean", "unless parsed.pin.size ≤ 64 &&", "unless parsed.pin.size ≤ 65 &&",
         lambda _: (sys.executable, "-IB", "tests/revision_five.py"), "invalid revision-5 signing schema accepted"),
    ):
        @plant(name)
        def run(scratch, path=path, before=before, after=after, test=test, diagnostic=diagnostic):
            replace_once(scratch / path, before, after)
            command(("lake", "build", "btc-policy-node", "node-test"), scratch)
            expect_failure(test(scratch), scratch, diagnostic)

    @plant("ruling-lookup-at-finish-only")
    def run(scratch):
        bind = "state.bindRuling checked owner.token {} auth.signatureTag carrier pin"
        replace_once(scratch / "Node/S25/Ingress.lean", bind.format("binding"), bind.format("shape"))
        replace_once(scratch / "Node/S25/Ingress.lean", "      let env := finishEnv committed reg preflight\n",
                     f"      let state := {bind.format('binding')}\n      let env := finishEnv committed reg preflight\n")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--unit"), scratch,
                       "node-test: S25 Duress copy in its preflight: bound false, Hot opened true, armed false, "
                       "released at its Hold true")

    @plant("long-operation-deadline")
    def run(scratch):
        replace_once(scratch / "Node/Supervisor.lean", "  let mut lost := false\n",
                     "  let mut lost := false\n  let begun ← client.now\n")
        replace_once(scratch / "Node/Supervisor.lean", "      if ← halted then throw .cancelled\n      let read",
                     "      if (← halted) || begun + 600000 ≤ (← client.now) then throw .cancelled\n      let read")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(chain(scratch), scratch, "node-test: scan state in the middle")

    for name, path, before, after, label in (
        ("config-pin-input-unwiped", "Node/Config.lean",
         "Secret.withBytes (output.copySlice 0 joined size output.size) use",
         "use (output.copySlice 0 joined size output.size)", "PIN hash input"),
        ("config-argon2-output-unwiped", "Node/Argon2.lean", "Secret.withBytes digest use",
         "use digest", "Argon2id output"),
        ("config-tagged-output-unwiped", "Node/TaggedHash.lean", "Secret.withBytes (state.extract 0 32) use",
         "use (state.extract 0 32)", "tagged hash output"),
    ):
        @plant(name)
        def run(scratch, path=path, before=before, after=after, label=label):
            replace_once(scratch / path, before, after)
            command(("lake", "build", "node-test"), scratch)
            expect_failure((".lake/build/bin/node-test", "config-wipes"), scratch,
                           f"node-test: buffer was not wiped for {label}", exact=True)

    @plant("config-short-combine-slack")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean", "  check (combineSlack ≥ 20) .combineSlack", "  pure ()")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(node_config_command(scratch / ".lake/config-evidence"), scratch,
                       "config combineSlack: expected 44 combine slack must be at least 20 seconds, got 0", exact=True)

    @plant("config-backend-host-name")
    def run(scratch):
        replace_once(scratch / "Node/Guardian.lean",
            '    unless backend.kind != .name do reject "backend" Error.backendAddress.diagnostic.2\n', "")
        command(("lake", "build", "btc-policy-node"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/setup_checks.py", "--only", "real"), scratch,
                       "a backend host name passed host input validation")

    @plant("config-size-unbounded")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean", "  check (input.size ≤ maxBytes) .oversized",
                     "  check (input.size ≤ maxBytes + 1) .oversized")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(node_config_command(scratch / ".lake/config-evidence"), scratch,
                       "config oversize: expected 145 a configuration holds at most 262144 bytes")

    @plant("config-operator-horizon")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean",
                     "  check (escapeOperator.isNone || deliveryHorizon < combineSlack) .operatorHorizon", "  pure ()")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(node_config_command(scratch / ".lake/config-evidence"), scratch,
                       "config escape-operator-horizon: expected 118 escape operator needs a delivery horizon "
                       "below the combine slack, got 0", exact=True)

    @plant("config-operator-mainnet")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean",
                     "  check (doc.escapeOperator.isNone || network != .bitcoin) .operatorMainnet", "  pure ()")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(node_config_command(scratch / ".lake/config-evidence"), scratch,
                       "config escape-operator-mainnet: expected 147 escape operator is for test networks only, got 422 "
                       "network bitcoin needs the explicit pilot setting --pilot-mainnet",
                       exact=True)

    @plant("config-zero-duress-delay")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean", "  check (duressDelay > 0) .duressZero", "  pure ()")
        command(("lake", "build", "node-test"), scratch)
        expect_failure(node_config_command(scratch / ".lake/config-evidence"), scratch,
                       "config duressZero: expected 146 duress delay must be at least one second, got 0", exact=True)

    @plant("config-default-combine-slack")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean", '"combine_slack_secs" (some S25.Figures.defaultCombineSlack)',
                     '"combine_slack_secs" (some 60)')
        command(("lake", "build", "node-test"), scratch)
        expect_failure(node_config_command(scratch / ".lake/config-evidence"), scratch,
                       "config accepted: wrong export window", exact=True)

    @plant("health-peers-any-give-up")
    def run(scratch):
        replace_once(scratch / "Node/Health.lean", "if row.member == member && row.unanswered then",
                     "if row.member == member then")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((".lake/build/bin/node-test", "s25-state"), scratch,
                       "S25 peer report rose with the last attempt answered")

    @plant("envelope-sender-unbound")
    def run(scratch):
        replace_once(scratch / "Node/Envelope.lean", "h.sender == identity.id || bound.any (· != h.sender)",
                     "h.sender == identity.id")
        command(("lake", "build", "node-test", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-IB", "tests/revision_five.py"), scratch,
                       "another member's certificate carried a signed envelope")

    for name, source, original, mutant, diagnostic in (
            ("read-unauthenticated", "Node/Server.lean",
             "      unless arrival.caller.reads request.credential do return .unauthenticated\n", "",
             "unauthenticated reads differ: "),
            ("read-member-certificate", "Node/Routes.lean",
             "caller == .loopback || caller == .coordinator || credential", "caller != .anonymous || credential",
             "unauthenticated reads differ: "),
            ("tls-drop-skipped", "Node/Server.lean",
             "          if caller.dropped path then return .error .dropped\n", "",
             "not dropped before its body: /channel from unbound"),
            ("tls-arrival-unpinned", "Node/Server.lean",
             "pins.find? (some ·.1 == arrival)", "pins.head?",
             "served at an address its endpoint does not pin: 127.0.0.1 at ::1"),
            # Every arrival is let in to its handshake, so strangers hold the share before any is known.
            ("share-after-handshake", "Node/Server.lean",
             "common := maxConnections - keptConnections, each := keptConnections / book.members.length",
             "common := maxConnections",
             "a relay was not served while a stranger took every place it could: 127.0.0.2"),
            ("header-deadline-after-handshake", "Node/Server.lean",
             "    let alarm ← timer.next\n    let mut count", "    let alarm ← timer.next\n    socket.arm\n    let mut count",
             "the header deadline did not run from the arrival: "),
            ("share-name-kept-from-startup", "c/node.c",
             "    if (found != NULL)\n        lean_dec(lean_st_ref_swap(heard, address_texts(found)));\n", "    (void)heard;\n",
             "a dial did not leave the last address found: "),
            ("tls-binding-unverified", "c/node.c",
             "        if (tls_binding_valid(tls->keys[i], digest, &proof))", "        if (i == 0)",
             "F74 vector member-2: class 4, expected 6"),
            ("tls-shared-binding-tag", "c/node.c",
             'tls_coordinator_tag[] = "btc-policy/tls-coordinator-binding/v0"',
             'tls_coordinator_tag[] = "btc-policy/tls-channel-binding/v0"',
             "F74 vector coordinator: class 1, expected 2"),
            ("tls-ber-header-admitted", "c/node.c",
             "!der_elements(der, der + size, 16)", "!der_elements(der, der, 16)",
             "F74 vector long-form-subject: class 4, expected 0"),
            ("tls-ber-default-admitted", "c/node.c",
             "i2d_X509(cert, &again) == (long)size &&\n        memcmp(again, der, size) == 0;",
             "i2d_X509(cert, &again) > 0;",
             "F74 vector critical-false: class 4, expected 0"),
            ("tls-second-certificate-admitted", "c/node.c",
             "return extensions == size - widths - leaf ? leaf : 0;", "return extensions <= size ? leaf : 0;",
             "a caller that sent its leaf and another certificate finished its handshake"),
            ("tls-date-day-unchecked", "c/node.c", "day >= 1 && day <= days &&", "day >= 1 && day <= days + 31 &&",
             "F74 vector impossible-not-after: class 4, expected 0")):
        @plant(name)
        def run(scratch, source=source, original=original, mutant=mutant, diagnostic=diagnostic):
            replace_once(scratch / source, original, mutant)
            command(("lake", "build", "node-test"), scratch)
            expect_failure((sys.executable, "-I", "tests/node/tls_checks.py"), scratch, diagnostic)

    @plant("ceremony-evidence-copy")
    def run(scratch):
        replace_once(scratch / "tests/node/ceremony.py", "            public_evidence(evidence, vault, allow_weak_kdf)",
                     "            public_evidence(evidence, vault, allow_weak_kdf)\n"
                     "            write_private(evidence / 'copied-input', vault.pins[0].decode())")
        expect_failure(ceremony_command(scratch / ".lake/ceremony-evidence"), scratch,
                       "ceremony: evidence scan found a ceremony secret", exact=True)


    @plant("decode-wipe-in-verifier")
    def run(scratch):
        replace_once(scratch / "lakefile.toml", 'name = "btc-policy-verify"\nroot = "Main"',
                     'name = "btc-policy-verify"\nroot = "Main"\nmoreLinkObjs = ["secp-shim/nodeO"]')
        command(("lake", "build", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tools/node_elf.py", ".lake/build/bin"), scratch,
                       "ELF symbols: btc-policy-verify: reserved native symbol btc_policy_node_wipe_bytes", exact=True)


    @plant("node-panic-accessor")
    def run(scratch):
        replace_once(scratch / "Node/Main.lean", 'def usage : String :=\n  "Usage: btc-policy-node --help\\n       btc-policy-node --endpoint HOST:PORT',
                     'def usage : String := (#["Usage: btc-policy-node --help"] : Array String)[1]! ++ "\\n       btc-policy-node --endpoint HOST:PORT')
        command(("lake", "build", "Node.Main"), scratch)
        expect_failure(WALK, scratch, "panic-free walk: Node.Main.usage reaches GetElem?.getElem!",
                       extra_env={"BTC_POLICY_WALK_ROOT": "node"})

    @plant("node-walk-core-override")
    def run(scratch):
        # The verifier links no `S25Core.Release`, so only the node's walk can name this one.
        with (scratch / "S25Core/Release.lean").open("a") as module:
            module.write("\ndef S25.controlFast : Nat := 2\n"
                         "@[implemented_by S25.controlFast] def S25.controlSlow : Nat := 1\n")
        command(("lake", "build", "Node.Main"), scratch)
        expect_failure(WALK, scratch, "error: S25.controlSlow has an implemented_by attribute",
                       extra_env={"BTC_POLICY_WALK_ROOT": "node"})

    @plant("node-handle-inductive")
    def run(scratch):
        replace_once(scratch / "Node/Poison.lean", "private def Cell : Type := CellType.type\n\n"
                     "private instance : Nonempty Cell := CellType.property\n",
                     "private inductive Cell where | unavailable\n\n"
                     "private instance : Nonempty Cell := ⟨.unavailable⟩\n")
        command(("lake", "build", "Node.Main"), scratch)
        expect_failure(WALK, scratch, "which is not opaque, to native code",
                       extra_env={"BTC_POLICY_WALK_ROOT": "node"})

    @plant("node-handle-alias")
    def run(scratch):
        replace_once(scratch / "Node/Poison.lean", "private def Cell : Type := CellType.type\n\n"
                     "private instance : Nonempty Cell := CellType.property\n",
                     "private def Cell : Type := UInt64\n\n"
                     "private instance : Nonempty Cell := ⟨(0 : UInt64)⟩\n")
        command(("lake", "build", "Node.Main"), scratch)
        expect_failure(WALK, scratch, "Cell, which is not opaque, to native code",
                       extra_env={"BTC_POLICY_WALK_ROOT": "node"})

    @plant("operator-panic-accessor")
    def run(scratch):
        replace_once(scratch / "Operator/Main.lean", 'def usage : String := "Usage: btc-policy-operator --help"',
                     'def usage : String := (#["Usage: btc-policy-operator --help"] : Array String)[1]!')
        command(("lake", "build", "Operator.Main"), scratch)
        expect_failure(WALK, scratch, "panic-free walk: Operator.Main.usage reaches GetElem?.getElem!",
                       extra_env={"BTC_POLICY_WALK_ROOT": "operator"})

    @plant("node-mainnet-without-pilot")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean", "    check pilot .mainnetPilot\n", "")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "refuse"), scratch,
                       "kit: mainnet endorsement passed: without-pilot", exact=True)

    @plant("node-mainnet-with-test-override")
    def run(scratch):
        replace_once(scratch / "Node/Config.lean", "    check (!overridden) .mainnetOverride\n", "    let _ := overridden\n")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "refuse"), scratch,
                       "kit: mainnet endorsement passed: weak-kdf", exact=True)

    @plant("operator-test-signer-signs-mainnet")
    def run(scratch):
        replace_once(scratch / "Operator/Vault.lean", 'if s.vault.network == "bitcoin" then',
                     'if s.vault.network == "mainnet" then')
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "refuse"), scratch,
                       "kit: the built-in test signer took a mainnet vault", exact=True)


    @plant("ceremony-shared-parent-admitted")
    def run(scratch):
        replace_once(scratch / "Operator/Ceremony.lean", "  match ← directoryNamespace directory.toString with",
                     "  match (← directoryNamespace directory.toString) % 1 with")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/setup_checks.py", "--only", "coordinator"), scratch,
                       "a group-writable setup parent was not refused")

    @plant("ceremony-read-auth-not-boolean")
    def run(scratch):
        replace_once(scratch / "Operator/Ceremony.lean", '    | some _ => throw s!"{name} must be true or false"',
                     "    | some _ => pure false")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/setup_checks.py", "--only", "coordinator"), scratch,
                       "invalid setup input reached pairing: read_auth")

    @plant("ceremony-budget-ignored")
    def run(scratch):
        replace_once(scratch / "Operator/Ceremony.lean", "  let budget := spec.pinBudget", "  let budget : PinBudget := {}")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/setup_checks.py", "--only", "coordinator"), scratch,
                       "the requested budget block")

    @plant("assembly-before-confirmation")
    def run(scratch):
        replace_once(scratch / "Operator/Setup.lean", "      let record ← Ceremony.confirmLock spec\n",
                     "      let record : List (String × String) := []\n")
        command(("lake", "build", "btc-policy-operator"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/setup_checks.py", "--only", "coordinator"), scratch,
                       "a guardian was paired before the timelock confirmation")

    for name, source, original, mutant, diagnostic in (
            ("short-lock-takes-fixed-word", "Operator/Ceremony.lean", '  let typed := short && spec.network == "bitcoin"\n',
             "  let typed := false\n", "the assembly of a lock of 179.99 days was written after 'yes\\n'"),
            ("option-half-given", "Operator/Ceremony.lean", "    if (Json.field value name).isSome then\n", "    if false then\n",
             "the ceremony took user_pubkey beside it"),
            ("option-hot-fingerprint-admitted", "Verifier/ManifestIndependence.lean", " || recovery.any hotOrigins.contains then",
             " then", "the ceremony took this input: a recovery key and the Hot wallet share a fingerprint"),
            ("option-ancestors-uncompared", "Verifier/ManifestIndependence.lean",
             "if found.points.any (fun x _ => held.contains x) || points.any found.points.contains then",
             "if found.points.any (fun x _ => held.contains x) then",
             "the ceremony took this input: one account for a vault key and the Hot wallet"),
            ("policy-keys-uncompared", "Verifier/WalletPolicy.lean",
             "    unless hexEncode account.child == definite do throw (.child index)\n", "    discard <| pure definite\n",
             "offline verification of a policy file with guardians exchanged in keys"),
            ("policy-text-uncompared", "Verifier/WalletPolicy.lean",
             "  unless render shape (accounts.map (·.text)) == text do throw .notCanonical\n", "",
             "offline verification of a policy file with guardians exchanged in the template"),
            ("policy-unread-offline", "Main.lean", "    match ← verifyArtifacts (System.FilePath.mk directory) with",
             "    match ← readArtifacts (System.FilePath.mk directory) with",
             "offline verification of a policy file with guardians exchanged in keys"),
            ("policy-unlisted-offline", "Verifier/Reader.lean",
             "      if ← Artifact.walletPolicy.present directory then throw (.backupIndex .policyUnlisted)\n", "",
             "offline verification of a set whose index does not name the policy file"),
            ("global-key-taken", "Operator/Psbt.lean", "  if global.any (·.type == 1) then", "  if false then",
             "spend submit took a global extended key"),
            ("finalized-input-taken", "Operator/Psbt.lean", "entry.type == 7 || entry.type == 8", "entry.type == 7",
             "spend submit took a finalized input"),
            ("challenge-names-other-keys", "Operator/Vault.lean", "signers.drop (signers.length - 3)", "signers.take 3",
             "a challenge has other fields than OPR-94 names: "),
            ("successor-wallet-keys-uncompared", "Operator/Retire.lean", "for (key, name, wallet) in held new after do",
             "for (key, name, wallet) in held new [] do", "a successor with the two wallets in each other's place: exit 0"),
            ("successor-last-index-uncompared", "Operator/Retire.lean", "(min last (2 ^ 31 - 1) + 1)", "(min last (2 ^ 31 - 1))",
             "a successor with the last Hot key as a cold key: exit 0"),
            ("successor-kept-wallet-hides-key", "Operator/Retire.lean", "was.isNone || !stays", "!stays",
             "a successor whose Hot wallet, which stays, has the user key of this vault"),
            ("successor-set-unverified", "Operator/Retire.lean", "let (new, _) ← Backup.publicSet directory none",
             "let new ← Sealed.load directory", "a successor without one of its files"),
            ("retire-record-unflushed", "Operator/Retire.lean", "    writeNew path text\n",
             "    attempt (do (← IO.FS.Handle.mk path .writeNew).putStr text) \"cannot write\"\n", "a record cut short")):
        @plant(name)
        def run(scratch, source=source, original=original, mutant=mutant, diagnostic=diagnostic):
            replace_once(scratch / source, original, mutant)
            command(("lake", "build", "btc-policy-operator", "btc-policy-verify"), scratch)
            expect_failure((sys.executable, "-I", "tests/node/hardware.py"), scratch, "hardware: " + diagnostic)

    for name, source, original, mutant, diagnostic in (
            ("template-spelling-unchecked", "Node/Config.lean",
             "  check (input == (render manifest localValues).toUTF8) .canonical",
             "  discard (pure input : Except Error ByteArray)", "backup took the comment configuration"),
            ("template-local-values-unchecked", "Node/Config.lean",
             "  check (duressDelay > 0) .duressZero", "  pure ()", "backup took the timing configuration"),
            ("backup-index-open", "Operator/Backup.lean", 'unless member == "generation" || member == "files" do',
             "unless true do", "backup index was not closed"),
            ("backup-index-any-name", "Operator/Backup.lean",
             '    unless (Ceremony.artifactNames ++ [policyName]).contains name do\n',
             "    if false then\n", "backup index was not closed"),
            ("escape-proof-any-signers", "Operator/Backup.lean",
             "  unless !signers.isEmpty && made.script.opens (fun key => signers.any (·.spelling == key.spelling)) (· matches .older _ | .after _) do\n", "  if false then\n",
             "backup verify --escape-proof when nobody signed: "),
            ("escape-proof-one-signer", "Operator/Backup.lean",
             "  unless !signers.isEmpty && made.script.opens (fun key => signers.any (·.spelling == key.spelling)) (· matches .older _ | .after _) do\n", "  if signers.isEmpty then\n",
             "backup verify --escape-proof when one key signed: "),
            ("escape-proof-any-transaction", "Operator/Backup.lean", "  unless tx == made.tx do", "  if false then",
             "backup verify --escape-proof when the output is larger: "),
            ("artifact-limit-widened", "Operator/Common.lean", "some file => some file.limit",
             "some file => some (2 * file.limit)", "oversize manifest.json"),
            ("recovery-reads-live-limits", "Operator/Recovery.lean", "Sealed.load directory (cold := !live)",
             "Sealed.load directory", "recover refused an older set: plan on integer-hot-window-secs"),
            ("recovery-refuses-repeated-channel", "Verifier/Reader.lean", "    if !cold && channels.contains", "    if channels.contains",
             "recover refused an older set: plan on node-channel-repeated"),
            ):
        @plant(name)
        def run(scratch, source=source, original=original, mutant=mutant, diagnostic=diagnostic):
            replace_once(scratch / source, original, mutant)
            if source == "Node/Config.lean" and "render manifest localValues" in original:
                replace_once(scratch / source, "    check (input == (render m config.localValues).toUTF8) .canonical", "    pure ()")
            command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
            expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "desk"), scratch,
                           "kit: " + diagnostic)

    for name, source, original, mutant, diagnostic in (
        ("ceremony-file-mode-from-umask", "c/node.c",
         "fchmod(fd, S_IRUSR | S_IWUSR) == 0 || (public_artifact && modeless(fd));", "true;",
         "setup file mode depends on umask"),
        ("independence-record-unwritten", "Operator/Setup.lean", '[("independence.txt", independence)]',
         '[("independence.txt", "")]', "independence.txt lacks a compared key"),
        ("custody-on-stdout", "Operator/Setup.lean", "      Coordinator.warn Ceremony.custody\n",
         "      IO.println Ceremony.custody\n", "the custody warning was not sent to standard error"),
        ("short-hold-unasked", "Operator/Ceremony.lean", "  if hold < duress then\n", "  if false then\n",
         "the question about a Hold of 120 s below the duress delay: "),
        ("left-out-wait-is-one-hour", "Operator/Ceremony.lean", "def standardWait : Nat := 21600",
         "def standardWait : Nat := 3600", "a left-out wait is not six hours: "),
    ):
        @plant(name)
        def run(scratch, source=source, original=original, mutant=mutant, diagnostic=diagnostic):
            replace_once(scratch / source, original, mutant)
            command(("lake", "build", "btc-policy-operator"), scratch)
            expect_failure((sys.executable, "-I", "tests/node/setup_checks.py", "--only", "coordinator"), scratch, diagnostic)

    for name, source, original, mutant, suite, diagnostic in (
            ("independence-cosigners-uncompared", "Verifier/ManifestIndependence.lean",
             "    if cosigner.points.any fun x _ => held.contains x then throw .intersection\n", "",
             "tests/revision_five.py", "CNF-78 one extended key: "),
            ("independence-parity-compared", "Verifier/ManifestIndependence.lean", "(key.drop 2).toString", "key",
             "tests/revision_five.py", "CNF-78 the opposite parity: "),
            ("escape-wallet-lock-plain", "Verifier/EscapeWallet.lean", "≤ lock % 2 ^ 16", "≤ lock",
             "tests/revision_five.py", "CNF-196 bitcoin wsh(and_v(v:older(65536),multi(2,A,B,C))): "),
            ("escape-wallet-guardian-skips", "Node/Config.lean", "(validateAssembly manifest descriptor walletId coordinator)",
             "(validateAssembly manifest descriptor walletId coordinator (cold := true))",
             "tests/node/setup_checks.py", "a guardian answered a weak mainnet escape wallet with {'error': 'network'}"),
    ):
        @plant(name)
        def run(scratch, source=source, original=original, mutant=mutant, suite=suite, diagnostic=diagnostic):
            replace_once(scratch / source, original, mutant)
            more = () if "revision" in suite else ("btc-policy-node", "btc-policy-operator")
            command(("lake", "build", "btc-policy-verify", "node-test", *more), scratch)
            expect_failure((sys.executable, "-IB", suite), scratch, diagnostic)

    @plant("escape-wallet-else-ignored")
    def run(scratch):
        replace_once(scratch / "Verifier/DescriptorGrammar.lean",
                     "left.opens holds met || right.opens holds met\n  | .thresh", "left.opens holds met\n  | .thresh")
        # The proof of the first answer holds for this reading too, with one case fewer to write out.
        replace_once(scratch / "Verifier/EscapeWallet.lean", "  case case17 condition left right => "
                     "exact h.imp (fun both => ⟨condition both.1, left both.2⟩) right\n", "")
        command(("lake", "build", "btc-policy-verify", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/revision_five.py"), scratch,
                       "CNF-196 bitcoin wsh(andor(multi(2,A,B),older(2016),multi(2,C,D))): ")

    @plant("backup-retired-member-admitted")
    def run(scratch):
        vault = scratch / "Operator/Vault.lean"
        replace_once(vault, '    if member == "descriptor" then', "    if false then")
        replace_once(vault, 'unless member == "vault_descriptor" || member == "network" do',
                     'unless member == "vault_descriptor" || member == "network" || member == "descriptor" do')
        replace_once(vault, '(Json.field backup "vault_descriptor").bind Json.text',
                     '((Json.field backup "vault_descriptor").orElse fun _ => Json.field backup "descriptor").bind Json.text')
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py"), scratch,
                       "kit: backup verify took a descriptor backup without vault_descriptor")

    @plant("test-sign-group-unchecked")
    def run(scratch):
        replace_once(scratch / "Operator/TestSign.lean", "  let group ← classify vault members",
                     '  let group : Group := .cold ""')
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py"), scratch, "kit: a bad group reached the key: ")

    @plant("watch-hook-inherits-streams")
    def run(scratch):
        replace_once(scratch / "Operator/Watch.lean", "stdout := .null, stderr := .null", "stdout := .inherit, stderr := .inherit")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py"), scratch, "kit: the hook's output reached the watch's streams")

    @plant("watch-hook-killed-unchecked")
    def run(scratch):
        replace_once(scratch / "c/node.c", "                   WEXITED | WNOHANG | WNOWAIT) == 0 &&\n",
                     "                   WEXITED | WNOHANG | WNOWAIT) <= 0 &&\n")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "watch"), scratch,
                       "kit: watch killed by the PID of a hook that was reaped")

    @plant("status-catching-up-accepted")
    def run(scratch):
        replace_once(scratch / "Operator/Status.lean",
                     '(state, "VAULT COINS STILL CATCHING UP: AUTOMATIC ESCAPE UNAVAILABLE")',
                     '("ready", "vault coins catching up")')
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "reads"), scratch,
                       "kit: status missed the ready health recheck: ")

    @plant("status-window-per-guardian")
    def run(scratch):
        replace_once(scratch / "Operator/Status.lean",
                     "  let last ← together first (recheck net ((← IO.monoMsNow) + 15000))\n",
                     "  let last ← first.mapM fun reads => do recheck net ((← IO.monoMsNow) + 15000) reads\n")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "reads"), scratch,
                       "kit: status did not use one shared recheck period: ")

    @plant("status-recheck-ages-heartbeats")
    def run(scratch):
        replace_once(scratch / "Operator/Status.lean",
                     "  let rows := last.map fun reads => guardian net reads stale\n",
                     "  let now ← Coordinator.unixNow\n"
                     "  let rows := last.map fun reads => guardian net { reads with asked := now } stale\n")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "reads"), scratch,
                       "kit: status aged a heartbeat by the recheck period: ")

    @plant("status-busy-guardian-lost")
    def run(scratch):
        replace_once(scratch / "Operator/Client.lean", "answer.any (·.1 == 429) && next < last", "false")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "reads"), scratch,
                       "kit: status took a busy guardian for a lost one: ")

    for name, old, new, diagnostic in (
            ("status-guardians-in-turn", "  let jobs ← items.mapM fun item => IO.asTask (act item) .dedicated\n"
             "  jobs.mapM fun job => do IO.ofExcept (← IO.wait job)\n", "  items.mapM act\n",
             "dead guardians cost more than the time of one read: "),
            ("status-unread-health-hides-rest", "  let (events, heard) ← IO.ofExcept (← IO.wait events)\n",
             "  let (events, heard) ← IO.ofExcept (← IO.wait events)\n"
             '  unless health.isOk do return ⟨index, asked, health, .error "unreachable", .error "unreachable", heard⟩\n',
             "a failed health read hid what else a guardian said: "),
            ("status-recheck-ends-unread", "while !chainReady reads.health do", "while reads.health.isOk && !chainReady reads.health do",
             "status missed the ready health recheck: "),
            ("status-contradicting-link-read", '    guard (flag row "ok" == some !failing)\n', "",
             "status took a health answer that contradicts itself or lacks a part: ")):
        @plant(name)
        def run(scratch, old=old, new=new, diagnostic=diagnostic):
            replace_once(scratch / "Operator/Status.lean", old, new)
            command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
            expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "reads"), scratch, "kit: " + diagnostic)

    @plant("status-journal-before-answers")
    def run(scratch):
        replace_once(scratch / "Operator/Status.lean", "  let record ← journal\n", "")
        replace_once(scratch / "Operator/Status.lean", "  let first ← together",
                     "  let record ← journal\n  let first ← together")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "watch"), scratch,
                       "kit: an own spend taken for a foreign one by status: ")

    for name, case, old, new, diagnostic in (
            ("submit-takes-another-commitment", "passed_over",
             "    if (Json.field row \"commitment_id\").bind Json.text != some expected then throw \"another commitment id\"\n",
             "", "a guardian passed over: "),
            ("submit-delivery-forgotten", "passed_over", "possible := earlier || received }", "possible := received }",
             "a guardian passed over: "),
            ("submit-warning-unchecked", "lost_streams",
             '    unless ← write? IO.getStderr warning do throw "nothing was sent: the warning could not be written"\n',
             "    let _ ← write? IO.getStderr warning\n", "a request went out without its warning: "),
            ("submit-lost-report-ignored", "lost_streams", "  unless ← write? IO.getStderr text do failed.set true\n",
             "  let _ ← write? IO.getStderr text\n", "a lost report ended the watch: "),
            ("submit-record-after-offer", "observed", """    Record.add route.journal {
      id := start.id, txids := (approved.primary :: approved.escape.toList).map (·.txid)
      display := approved.display, time := wall, outpoints := approved.escape.map fun _ => points }
    unless ← write? IO.getStderr warning do throw "nothing was sent: the warning could not be written"
    offer net body route.first deadline start
""", """    unless ← write? IO.getStderr warning do throw "nothing was sent: the warning could not be written"
    let sent ← offer net body route.first deadline start
    Record.add route.journal {
      id := start.id, txids := (approved.primary :: approved.escape.toList).map (·.txid)
      display := approved.display, time := wall, outpoints := approved.escape.map fun _ => points }
    return sent
""", "the record was not written before the first request byte"),
            ("submit-watch-takes-any-output", "observed", """    return (← read output "gettxout") == approved.sought.output
""", """    let _ ← read output "gettxout"
    return true
""", "a mismatched output ended the watch: "),
            ("submit-saved-replaced", "observed", "(IO.FS.Handle.mk path .writeNew)", "(IO.FS.Handle.mk path .write)",
             "a saved request was replaced: "),
            ("submit-unconfirmed", "unconfirmed",
             '  unless ← Node.Secret.confirmLine "SPEND" do throw "not confirmed: nothing was sent"\n',
             '  let _ ← Node.Secret.confirmLine "SPEND"\n', "a spend went on without its exact confirmation: "),
            ("submit-pin-kept-in-watch", "wiped", """  let delivery ← withPin fun pin => deliver vault route approved pin expiryAt keep
  let failed ← IO.mkRef false
  let observed ← settle route approved delivery "" failed undelivered
  return observed && !(← failed.get)
""", """  withPin fun pin => do
    let delivery ← deliver vault route approved pin expiryAt keep
    let failed ← IO.mkRef false
    let observed ← settle route approved delivery "" failed undelivered
    return observed && !(← failed.get)
""",
             "secrets in memory during the watch: "),
            ("submit-body-unwiped", "wiped", "  finally Node.Secret.wipe body\n", "  finally pure ()\n",
             "secrets in memory during the watch: "),
            ("refresh-batch-after-unobserved", "batches", "=> going ← settle route approved delivery label failed\n",
             "=> let _ ← settle route approved delivery label failed\n",
             "a batch went out after one that was not observed: "),
            ("freeze-draws-expiry", "frozen", "  sendSpend vault route approved (fun _ => expiry) (undelivered :=\n",
             "  sendSpend vault route approved (· + 1200) (undelivered :=\n", "freeze did not send the saved request again: "),
    ):
        @plant(name)
        def run(scratch, case=case, old=old, new=new, diagnostic=diagnostic):
            replace_once(scratch / "Operator/Coordinator.lean", old, new)
            command(("lake", "build", "btc-policy-node", "btc-policy-operator"), scratch)
            expect_failure((sys.executable, "-I", "tests/node/submit.py", ".lake/build/bin", "--only", case), scratch,
                     "submit: " + diagnostic)

    for name, source, old, new, diagnostic in (
            ("status-repeats-peer-text", "Status", '.getD "UNKNOWN"',
             '.getD (((Json.field entry "kind").bind Json.text).getD "UNKNOWN")', "status repeated what a guardian chose: "),
            ("watch-repeats-peer-text", "Watch", 's!"guardian {index} reports that a vault coin left by the recovery',
             's!"guardian {index} reports in {read.fresh.map (·.1.txid)} that a vault coin left by the recovery',
             "watch repeated what a guardian chose: "),
            ("status-count-unbounded", "Status", "if count ≤ mostShown then toString count", "if true then toString count",
             "status repeated what a guardian chose: "),
            ("status-age-unbounded", "Status", "else if age ≤ mostShown then", "else if true then",
             "status told the age of an old heartbeat: "),
            ("pending-names-unbounded", "Status", ").take mostShown", ")", "pending: "),
            ("watch-counts-foreign", "Watch", 'level := "unrequested"', 'level := s!"{foreign.length} pending"',
             "watch told how many ids a guardian lists: "),
            ("watch-second-foreign-silent", "Watch", "renewed := foreign.any fresh", "renewed := foreign.isEmpty && ids.any fresh",
             "watch missed a second foreign commitment or a guardian that reports a Recovery spend: "),
            ("pending-prints-foreign-id", "Status", 's!"unrecognized {n}"', 's!"unrecognized {n} {id}"',
             "pending repeated an id that a guardian chose: "),
            ("record-missing-reads-empty", "Status",
             '    throw s!"the record {path} does not exist: check --journal. The record of a new desk is an empty file"\n',
             "    return {}\n", "a missing record was read as an empty one: ")):
        @plant(name)
        def run(scratch, source=source, old=old, new=new, diagnostic=diagnostic):
            replace_once(scratch / f"Operator/{source}.lean", old, new)
            command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
            expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "watch"), scratch, "kit: " + diagnostic)

    for name, source, old, new, diagnostic in (
            ("watch-recovery-explained", "Watch", 'let explained := kind == "UNRECOGNIZED_SPEND" && ', "let explained := ",
             "watch explained a spend wrongly: "),
            ("watch-last-words-lost", "Status", "pendingRead := !unread, queue,", "pendingRead := !unread,",
             "a failed health read lost a spend: "),
            ("watch-dropped-reject-read-as-none", "Status", "if queue.held < cursor then [] else", "",
             "watch counted rejects of a queue that dropped events: "),
            ("watch-unread-queue-ends-burst", "Watch", "index != row.index || recent at_",
             "index != row.index || (row.queue.isSome && recent at_)", "watch reject bursts differ: "),
            ("watch-gap-untold", "WatchMemory", 'then some "alerts dropped" else none', "then none else none", "watch did not tell of lost events: "),
            ("watch-consumed-before-line", "Watch", "if let (true, some file) := (heard, file) then", "if let some file := file then",
             "an event was kept as consumed before its line: "),
            ("watch-file-holds-text", "WatchMemory", "  hexEncode (sha256 s!",
             '  if spend.kind == "UNRECOGNIZED_SPEND" then spend.txid else hexEncode (sha256 s!',
             "the watch file holds more or less than cursors and hashes: "),
            ("bearers-line-unchecked", "Main", "!found.any (·.1 == index) &&", "true ||",
             "a file of credentials was taken: "),
            ("watch-record-forgotten", "Watch", "      held.get\n", "      return {}\n",
             "a watch whose record went away: "),
            ("bearer-on-loopback", "Client", "return { vault, linker := guard.linker }", "return { vault, linker := guard.linker, bearers }",
             "a loopback guardian was given a credential")):
        @plant(name)
        def run(scratch, source=source, old=old, new=new, diagnostic=diagnostic):
            replace_once(scratch / f"Operator/{source}.lean", old, new)
            command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
            expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "queue"), scratch, "kit: " + diagnostic)

    @plant("derivation-sent-on")
    def run(scratch):
        replace_once(scratch / "Operator/Psbt.lean", " && entry.type != 6)", ")")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/submit.py", ".lake/build/bin", "--only", "parents"), scratch,
                       "submit: a field that only a signer needs was sent on: ")

    @plant("submit-node-wraps")
    def run(scratch):
        replace_once(scratch / "Operator/Main.lean", "  unless first < vault.nodes.length do throw", "  if false then throw")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/submit.py", ".lake/build/bin", "--only", "refused_early"), scratch,
                       "submit: a guardian past the last one was taken: ")

    @plant("freeze-needs-cookie")
    def run(scratch):
        replace_once(scratch / "Operator/Main.lean", "  if ttl then discard (Core.open args)\n", "  discard (Core.open args)\n")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/submit.py", ".lake/build/bin", "--only", "frozen"), scratch,
                       "submit: a freeze waited for Bitcoin Core's cookie: ")

    for name, source, old, new, case, diagnostic in (
            ("cookie-link-followed", "c/node.c", "O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK", "O_RDONLY | O_CLOEXEC | O_NONBLOCK",
             "refused_early", "a cookie file was not judged as opened: link"),
            ("cookie-shared-admitted", "c/node.c", "info.st_uid != geteuid() || (info.st_mode & 077) != 0", "info.st_uid != geteuid()",
             "refused_early", "a cookie file was not judged as opened: shared"),
            ("cookie-limit-widened", "Operator/Vault.lean", "def cookieLimit : Nat := 4096", "def cookieLimit : Nat := 4097",
             "refused_early", "a cookie file was not judged as opened: large"),
            ("cookie-head-unwiped", "Node/Http.lean", "    Secret.wipe header\n", "", "wiped",
             "secrets in memory during the watch: "),
            ("sign-reply-at-length", "Operator/Client.lean", ' (toEnd := path == "/sign")', "", "passed_over",
             "a guardian passed over: ")):
        @plant(name)
        def run(scratch, source=source, old=old, new=new, case=case, diagnostic=diagnostic):
            replace_once(scratch / source, old, new)
            command(("lake", "build", "btc-policy-node", "btc-policy-operator"), scratch)
            expect_failure((sys.executable, "-I", "tests/node/submit.py", ".lake/build/bin", "--only", case), scratch,
                           "submit: " + diagnostic)

    for name, source, old, new, case, diagnostic in (
            ("plan-null-ignored", "Inventory", "reading.prove anchor rows gone |", "reading.prove anchor rows [] |",
             "altered", "plan: a coin gone with no spender"),
            ("plan-close-skipped", "Inventory", "    for (coin, live) in opened.reverse do\n",
             "    for (coin, live) in opened.reverse.take 0 do\n", "altered", "plan: a coin gone at the close"),
            ("plan-mempool-unread", "Inventory", "pointParams point},true", "pointParams point},false",
             "confirms", "plan: a coin read without the mempool"),
            ("plan-network-unchecked", "Inventory", '    unless ← read (Node.Backend.identity network info) "chain" do\n',
             '    if !(← read (Node.Backend.identity network info) "chain") && false then\n', "altered", "plan: another network"),
            ("plan-header-unchecked", "Inventory",
             '  unless holds do throw (fault "a header is not the active block\'s at its height")\n', "",
             "altered", "plan: a header off the active chain"),
            ("plan-rows-unbounded", "Plan", "unless rows ≤ budget.rows do", "unless rows ≤ 2 * budget.rows do",
             "altered", "plan: 1025 coins"),
            ("plan-parent-unsigned", "Plan", "found := (← signed key digest item)",
             "found := true || (← signed key digest item)", "parents", "plan: one signature over another digest"),
            ("plan-recovery-as-parent", "Plan",
             "    unless ← normal vault user nodes (common.digest input vault.witness row.coin.amount) stack do throw unproved\n",
             "    unless stack.getLast? == some vault.witness ||\n"
             "        (← normal vault user nodes (common.digest input vault.witness row.coin.amount) stack) do throw unproved\n",
             "recovered", "plan: a Recovery as a parent"),
            ("plan-second-parent-ignored", "Plan",
             "  unless inputs.length == gone.length && gone.all fun row => inputs.contains (point row) do throw unavailable\n",
             "  unless inputs.length ≤ gone.length do throw unavailable\n", "unsupported", "plan: a second pending parent"),
            ("plan-change-confirmed", "Plan", "unless depth == 0 && output ==", "unless output ==",
             "parents", "plan: a confirmed change output"),
            ("plan-child-on-mainnet", "Compose", "t.vault.network != \"bitcoin\" && ", "", "coverage",
             "plan: an Escape for a child on mainnet: exit 0"),
            ("plan-change-optional", "Compose", "let first := t.pending.elim ({} : Pick) ({} : Pick).add", "let first : Pick := {}",
             "parents", "plan: a small unconfirmed change was left out"),
            ("plan-floor-without-left-out", "Compose", "total (t.pending.toList ++ t.coins) + t.young",
             "total t.pending.toList + t.young", "coverage", "plan: a vault of dust"),
            ("plan-floor-without-immature", "Compose", "total (t.pending.toList ++ t.coins) + t.young",
             "total (t.pending.toList ++ t.coins)", "coverage", "plan: a new coinbase over the floor"),
            ("plan-preview-unchecked", "Plan",
             '  unless ← Coordinator.write? IO.getStdout pair.preview do throw "the preview could not be written: nothing was planned"\n',
             "  let _ ← Coordinator.write? IO.getStdout pair.preview\n", "early", "plan: a lost preview left its files: "),
            ("refresh-age-without-margin", "Plan", "row.time + interval + min 86400 interval ≤", "row.time + interval ≤",
             "refreshes", "plan: a refresh: "),
            ("refresh-aside-over-cap", "Plan", "if 10 * batch.fee > batch.funds then", "if batch.fee > batch.funds then",
             "set_aside", "plan: a refresh with nothing to release: "),
            ("refresh-aside-parents-counted", "Plan", "let size := (written.map", "let size := (batches.map",
             "set_aside", "plan: a crowd of deposits: "),
            ("refresh-old-coin-silent", "Plan", "if 5 * span ≤ 6 *", "if 5 * span ≤ 5 *",
             "set_aside", "plan: an old coin left behind: "),
            ("plan-write-unflushed", "Common", "parts.forM file.putStr; file.flush", "parts.forM file.putStr", "early", "plan: a failed write left its files: 0"),
            ("plan-write-left", "Plan", "unless (← (IO.FS.removeFile path).toBaseIO) matches .ok _ do discard", "if false then discard",
             "early", "plan: a failed write left its files: 1"),
            ("recovery-immature-composed", "Recovery", "  if 0 < young then some", "  if false then some",
             "recovers", "plan: an immature Recovery: "),
            ("recovery-previous-unread", "Recovery", "unless packet.proven && ", "unless ",
             "recovers", "plan: finalize took no previous transaction: "),
            ("recovery-own-transaction-unread", "Recovery", "  unless found matches .null do\n", "  unless true do\n",
             "recovers", "plan: a repeated finalize: "),
            ("recovery-offer-unchecked", "Recovery", "if ready.isEmpty || (terms.refusal ready).isSome then", "if ready.isEmpty then",
             "recovers_long", "plan: one coin too small: "),
            ("recovery-needs-quotes", "Recovery", "    if fixed.isNone then throw", "    if true then throw",
             "recovers", "plan: a Recovery with --fee and no fee estimate: "),
            ("recovery-parents-unbounded", "Recovery", " && (rows.map (·.size)).sum ≤ Compose.parentLimit", "",
             "recovers_long", "plan: coins of one long transaction: "),
            ("malformed-derivation-taken", "Psbt", "entry.type != type || ", "true || ",
             "devices", "plan: finalize took a file that has a malformed derivation field: "),
            ("recovery-address-unproved", "../Verifier/Payee", "    if renderPayee network script == lowered then return script\n",
             "    return script\n", "recovers", "plan: a Recovery to no address: "),
            ("receive-mark-unread", "Funding", "match ← path.symlinkMetadata.toBaseIO with",
             'match ← (System.FilePath.mk "none").symlinkMetadata.toBaseIO with', "receives", "plan: a retired address was given: "),
            ("receive-network-unread", "Funding", "renderPayee vault.vault.network vault.script", 'renderPayee "regtest" vault.script',
             "receives", "plan: the deposit address: good-bitcoin: "),
            ("balance-young-left-out", "Funding", "Recovery.value tip.rows", "Recovery.value (tip.rows.filter (!·.immature tip.height))",
             "balances", "plan: a balance: coins of four ages: "),
            ("balance-nag-by-youngest", "Recovery", "(tip.rows.map vault.due).min?", "(tip.rows.map vault.due).max?",
             "balances", "plan: the warning at "),
            ("balance-nag-late", "Recovery", "if 2 * lock ≤ 3 * past then", "if 5 * lock ≤ 6 * past then",
             "balances", "plan: the warning at "),
            ("balance-lock-from-own-block", "Recovery", "row.since + lockSecs", "row.time + lockSecs",
             "balances", "plan: a balance: coins of four ages: "),
            ("rotate-unseen-coin-counts", "Rotate", "  if unseen > 0 then\n",
             "  if false then\n", "rotates", "plan: coins that were never seen and blocks that are gone"),
            ("rotate-escape-named-unshown", "Rotate", "  return (sweep, false)\n",
             "  return (sweep, true)\n", "rotates", "plan: blocks that are gone"),
            ("rotate-unproved-end-succeeds", "Rotate", "  let conclusive := settled.all (·.2)\n",
             "  let conclusive := true\n", "rotates", "plan: blocks that are gone"),
            ("rotate-cut-means-absent", "Rotate", "    unless whole do return { found, cut := some height }\n",
             "", "rotates", "plan: an Escape that an earlier run saw"),
            ("rotate-blocks-unread", "Rotate", "  let some since := (gone.map (·.time)).min? | return {}\n",
             "  let some since := (gone.take 0 |>.map (·.time)).min? | return {}\n", "rotates", "plan: an Escape that was spent on"),
            ("rotate-waiting-sweep-ends", "Rotate", "  if waiting > 0 then throw",
             "  if false then throw", "rotates", "plan: an Escape in the mempool"),
            ("rotate-first-pin-ends", "Rotate", "  if trace.found.contains sweep.payment then\n",
             "  if false then\n", "rotates_not", "plan: the payment of the pair"),
            ("rotate-futile-later", "Rotate", "\"Keep the watch running. A sweep of what is left begins with rotate plan, unless the vault is \" ++\n        \"locked down: then only Recovery moves it\"",
             "later", "rotates_not", "plan: the advice after the payment of the pair"),
            ("rotate-sweep-unrecorded", "Coordinator", "(fun _ => keep) (undelivered",
             "(fun _ => pure ()) (undelivered", "rotates", "plan: the record at the first request: "),
            ("rotate-late-deposit-unnamed", "Rotate", "{leftOut held tip.height names}",
             "{leftOut coins tip.height names}", "rotates", "plan: what the sweep leaves: "),
            ("rotate-one-file-taken", "Rotate", "  if ← sameFile path route.journal then throw",
             "  if false then throw", "rotates", "plan: one file for both records: "),
            ("rotate-missing-journal-taken", "Rotate", "  let _ ← Status.journalRows journal\n",
             "", "rotates", "plan: a record of requests that is not there"),
            ("rotate-lock-released", "WatchMemory", "    use found\n  finally discard lock.unlock.toBaseIO\n",
             "  finally discard lock.unlock.toBaseIO\n  use found\n", "rotates", "plan: a watch could start before the rotation was told complete"),
            ("rotate-watch-file-left", "WatchMemory", "    for old in [path, nextPath path] do\n",
             "    for old in [nextPath path] do\n", "rotates", "plan: the watch's file is still there: "),
            ("rotate-absent-file-deleted", "WatchMemory", "  let mut found := false\n",
             "  let mut found := true\n", "rotates", "plan: no file of a watch: "),
            ("rotate-ends-without-next", "Rotate", "    let ending := if successor.isNone then\n",
             "    let ending := if false then\n", "rotates", "plan: the report: "),
            ("rotate-record-named-as-watch", "Rotate", "[\".watch\", \".watch.lock\", \".watch.new\"].any",
             "[\".watch.lock\", \".watch.new\"].any", "rotates_not", "plan: a plan of a rotation: "),
            ("rotate-record-in-sweep", "Rotate", "    if ← inside out path then throw",
             "    if ← sameFile out path then throw", "rotates_not", "plan: a plan of a rotation: "),
            ("rotate-needs-no-next", "Rotate", "  if !sweepFirst && checked.isNone then\n",
             "  if false then\n", "rotates_not", "plan: a plan of a rotation: "),
            ("rotate-needs-a-sweep", "Rotate", "fun reason => return (← core.inventory cold.script cold.network, .error reason)",
             "fun reason => do\n        if true then throw reason\n        return (← core.inventory cold.script cold.network, .error reason)", "rotates_not", "plan: a vault without a Hot wallet: "),
            ("operator-report-unflushed", "Main", "  if ← Coordinator.write? IO.getStdout (report ++ \"\\n\") then return status\n",
             "  IO.println report\n  if true then return status\n", "receives", "plan: a report that nobody saw: "),
            ("plan-output-unlabelled", "Plan", "signers (labels := true)", "signers",
             "devices", "plan: a plan has other fields than OPR-94 names"),
            ("plan-policy-unchecked", "../Verifier/WalletPolicy", "  unless render shape (accounts.map (·.text)) == text do throw .notCanonical\n", "",
             "devices", "plan: a plan from a damaged wallet policy: "),
            ("operator-reply-end-awaited", "../Node/Http", "receive · limit cut (beyond := true)", "receive · limit cut (toEnd := true)",
             "replies", "plan: a reply of Bitcoin Core: a whole reply")):
        @plant(name)
        def run(scratch, source=source, old=old, new=new, case=case, diagnostic=diagnostic):
            replace_once(scratch / f"Operator/{source}.lean", old, new)
            command(("lake", "build", "btc-policy-operator", "btc-policy-verify"), scratch)
            expect_failure((sys.executable, "-I", "tests/node/plan.py", ".lake/build/bin", "--only", case), scratch, diagnostic)

    @plant("status-prints-history-number")
    def run(scratch):
        replace_once(scratch / "Operator/Status.lean", "chain := chainSync answer, history :=",
                     'chain := ((chainSync answer).1, (chainSync answer).2 ++\n'
                     '             (((Json.field answer "history_used").bind Json.nat).filter (· == 79)).'
                     'elim "" (fun raw => s!", history: {raw}")), history :=')
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "reads"), scratch,
                       "kit: status repeated a peer's history number: ")

    @plant("watch-escape-unavailable-omitted")
    def run(scratch):
        replace_once(scratch / "Operator/Watch.lean",
                     "++ locked ++ unavailable ++ history ++ failing",
                     "++ locked ++ history ++ failing")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "reads"), scratch,
                       "kit: watch Automatic Escape transitions differ: ")

    @plant("escape-wallet-admits-unbound")
    def run(scratch):
        replace_once(scratch / "Operator/EscapeWallet.lean", "  else if code < 4 then", "  else if code < 1 then")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py"), scratch, "kit: escape-wallet serve took no certificate")

    @plant("escape-child-fee-unbounded")
    def run(scratch):
        replace_once(scratch / "Operator/EscapeWallet.lean", "    unless due ≤ wallet.maxChildFee do\n",
                     "    unless true do\n")
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "escape"), scratch, "kit: ceiling 4879: ")

    @plant("escape-credential-unlocked")
    def run(scratch):
        wallet = scratch / "Operator/EscapeWallet.lean"
        replace_once(wallet, "Node.Secret.lockBytes bytes finally Node.Secret.wipe bytes", "Node.Secret.lockBytes bytes finally pure ()")
        replace_once(wallet, "let refused := fun (reason : String) => ", 'let refused := fun (reason : String) => if bytes.isEmpty then "" else ')
        command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "escape"), scratch,
                       "kit: the escape wallet holds outside locked memory ['credential'], and inside ['credential', 'request']", exact=True)

    for name, before, after, diagnostic in (
        ("escape-package-floor-unread", "max wallet.rate ((floor + 999) / 1000)", "wallet.rate", "kit: ceiling 6467: "),
        ("escape-relay-floor-unread", '(max (← amount "mempoolminfee") (← amount "minrelaytxfee"),', '(← amount "mempoolminfee",',
         "kit: ceiling 6468: "),
        ("escape-child-size-fixed", "needed made.vsize", "needed (54 + 68 * parent.coins.length)",
         "kit: ceiling 6159: HTTP 503, children paid [5440, 5562]"),
        ("escape-package-feerate-bounded", '\\"{child.hex}\\"],0"', '\\"{child.hex}\\"]"',
         "kit: the package was submitted under Bitcoin Core's own feerate bound"),
        ("escape-package-weight-unbounded", "unless parent.weight + child.weight ≤ maxPackageWeight do", "unless true do",
         "kit: a parent of 403369 weight units at a floor of 1000 sat/kvB was answered 200, its children paid [6160]"),
        ("escape-locked-wallet-served", "opens (fun _ => true) (· matches .hash)", "opens (fun _ => true) (fun _ => true)",
         "kit: an escape wallet whose descriptor is locked said "),
        ("escape-open-wallet-refused", "unless descriptor.output.opens (fun _ => true) (· matches .hash) do",
         'if (descriptor.canonical.splitOn "after(").length > 1 then',
         "kit: an escape wallet whose descriptor is open said "),
        ("escape-child-pays-another-script", "  let id ← hexBytes parent.txid 32 \"parent txid\"\n",
         "  let back := back.extract 0 2 ++ sha256 back\n  let id ← hexBytes parent.txid 32 \"parent txid\"\n",
         "kit: a child pays another script than the parent's output to the escape wallet: "),
        ("escape-child-of-named-outputs", "coins := coins.reverse }", "coins := coins.reverse.filter fun row => outputs.any (·.1 == row.1) }",
         "kit: the child for exports that name different outputs: "),
        ("escape-child-dust-guessed", "S25.dustThreshold back.data.toList", "546",
         "kit: the child for the least output that is not dust: "),
        ("escape-stated-fee-trusted", "    paid := (← submit wallet parent made) <|> paid\n", "    let _ ← submit wallet parent made\n",
         "kit: the child for an overstated fee: "),
        ("escape-replacement-without-relay", "old.fee + (relay * vsize + 999) / 1000", "old.fee", "kit: the child for a fee overstated by little: "),
        ("escape-last-line-unflushed", 'put s!"served', 'IO.println s!"served', "kit: a last line that was lost: "),
        ("escape-refusal-tells-number", '"the parent lacks an exported output"', 's!"the parent lacks an exported output: {index}"',
         "kit: a refusal told a number of the caller: "),
        ("escape-replaces-absent-child", "let replaced ← known.filterM (resident wallet)", "let replaced := known",
         "kit: the child for a risen floor and no earlier child: "),
        ("escape-child-kept-too-cheap", "if childFee known.vsize ≤ known.fee then", "if true then",
         "kit: a parent of 403368 weight units at a floor of 20001 sat/kvB was answered 503, its children paid [6160, 6160]"),
    ):
        @plant(name)
        def run(scratch, before=before, after=after, diagnostic=diagnostic):
            replace_once(scratch / "Operator/EscapeWallet.lean", before, after)
            command(("lake", "build", "btc-policy-node", "btc-policy-operator", "btc-policy-verify"), scratch)
            expect_failure((sys.executable, "-I", "tests/node/kit.py", "--only", "escape"), scratch, diagnostic)

    def link_test_hook(scratch):
        replace_once(scratch / "Node/Main.lean", 'def usage : String :=\n  "Usage: btc-policy-node --help\\n       btc-policy-node --endpoint HOST:PORT',
                     '@[noinline] def _root_.Node.TestHook.usage (program : String) : String := '
                     '"Usage: " ++ program ++ " --help"\n\n'
                     'def usage : String := _root_.Node.TestHook.usage "btc-policy-node" ++ "\\n       btc-policy-node --endpoint HOST:PORT')

    @plant("node-reached-hook")
    def run(scratch):
        link_test_hook(scratch)
        command(("lake", "build", "Node.Main"), scratch)
        expect_failure(WALK, scratch, "panic-free walk: Node.Main.usage reaches test declaration Node.TestHook.usage",
                       extra_env={"BTC_POLICY_WALK_ROOT": "node"})

    @plant("node-linked-hook")
    def run(scratch):
        link_test_hook(scratch)
        command(("lake", "build", "btc-policy-node"), scratch)
        expect_failure((sys.executable, "-I", "tools/node_elf.py", ".lake/build/bin"), scratch,
                       "btc-policy-node: test symbol lp_btc_x2dpolicy_x2dverifier_Node_TestHook_usage")

    for name, path, old, new, reason in (
        ("backend-redirect", "Node/Http.lean", 'then throw .redirect',
         'then pure ()', "redirect"),
        ("backend-rounding", "Node/BackendJson.lean", 'unless fraction.length == 8 do throw .malformed',
         'let fraction := (fraction.take 8).toString', "fractional satoshi"),
        ("backend-order", "Node/Backend.lean", 'unless ← liftExcept (identity network info) do throw .chain',
         'unless ← liftExcept (identity network info) do\n    let _ ← call c "getindexinfo"\n    throw .chain', "unexpected RPC"),
        ("backend-txid", "Node/Backend.lean", 'unless raw.id == claimed do throw .malformed\n  return raw',
         'return {raw with id := claimed}', "recomputed txid"),
        ("backend-wallet-timeout", "Node/Backend.lean", 'let reply ← call c "createwallet"',
         'let reply ← call { c with limits.quick := 600000 } "createwallet"', "createwallet outlived the quick deadline"),
    ):
        @plant(name)
        def run(scratch, path=path, old=old, new=new, reason=reason):
            replace_once(scratch / path, old, new)
            command(("lake", "build", "node-test"), scratch)
            expect_failure((".lake/build/bin/node-test", "backend"), scratch, "node-test: " + reason, exact=True)


    for name, path, old, new, target, case, diagnostic in (
        ("lifecycle-shed-pin", "Node/S25State.lean",
         "        try some <$> run owner\n",
         "        shared.releasePermit token\n        try some <$> run owner\n",
         "node-test", "faults", "shed reply differs by PIN or permit released before job finished"),
        ("lifecycle-outer-poison", "Node/S25State.lean",
         "        try some <$> run owner\n",
         "        try some <$> run owner catch error => do shared.poisonLatch; throw error\n",
         "node-test", "faults", "outside failure poisoned state"),
    ):
        @plant(name)
        def run(scratch, name=name, path=path, old=old, new=new, target=target, case=case,
                diagnostic=diagnostic):
            replace_once(scratch / path, old, new)
            if target is not None:
                command(("lake", "build", target), scratch)
            expect_failure((sys.executable, "-I", "tests/node/lifecycle.py", "--only", case),
                           scratch, "lifecycle: " + diagnostic, exact=True)


    @plant("relay-un-stretched-identity")
    def run(scratch):
        replace_once(scratch / "Node/Carrier.lean",
                     "  Argon2.withDigest params digest salt ByteArray.empty ByteArray.empty identity",
                     "  identity digest")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-I", "tests/node/kdf_vectors.py",
                        ".lake/build/bin/node-test", scratch),
                       scratch, "Carrier identity differs from the independent vector")


    @plant("envelope-fields-unwiped")
    def run(scratch):
        replace_once(scratch / "Node/Envelope.lean",
                     "  Secret.withBytes (field.bytes raw) fun bytes => do\n",
                     "  let bytes := field.bytes raw; do\n")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--live"), scratch,
                       "unauthenticated envelope field")

    @plant("envelope-digest-joined")
    def run(scratch):
        replace_once(scratch / "Node/Envelope.lean",
                     "  let mut out := Secret.buffer (fields.foldl (fun size field => size + field.size) 0)\n"
                     "  let mut offset := 0\n  for field in fields do\n"
                     "    out := field.copySlice 0 out offset field.size\n    offset := offset + field.size\n"
                     "  return out\n",
                     "  return fields.foldl (· ++ ·) .empty\n")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--live"), scratch,
                       "channel digest input")


    @plant("live-spend-refused")
    def run(scratch):
        # A heap scan after a refused Spend says nothing about an accepted one.
        replace_once(scratch / "Tests/NodeTest/S25Ingress.lean",
                     "fixture (System.FilePath.mk directory) (sendRelay := sent.modify (· + 1))",
                     "fixture (System.FilePath.mk directory) (fail := true) (sendRelay := sent.modify (· + 1))")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--live"), scratch,
                       "AssertionError: S25 live answer to normal.json: ")

    @plant("live-relay-unsent")
    def run(scratch):
        replace_once(scratch / "Node/S25/Ingress.lean", "  if row.recipients.isEmpty then\n",
                     "  if !row.recipients.isEmpty then\n    started.set true\n")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--live"), scratch,
                       "AssertionError: S25 live ingress queued no relay for both peers: ")

    @plant("receive-moved-unwiped")
    def run(scratch):
        # A short read, which the Lean runtime moves out of the buffer it was received in.
        replace_once(scratch / "c/node.c", "        WIPE(bytes, (size_t)count);\n        lean_dec(moved);\n",
                     "        lean_dec(moved);\n")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--live"), scratch,
                       "AssertionError: S25 live ingress heap retained ")

    @plant("signature-hex-boxed")
    def run(scratch):
        replace_once(scratch / "Node/Envelope.lean",
                     "!Secret.anyByte bytes (fun b => !((48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)))",
                     "bytes.data.all (fun b => (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102))")
        command(("lake", "build", "node-test"), scratch)
        expect_failure((sys.executable, "-IB", "tests/s25_ingress.py", "--live"), scratch,
                       "boxed channel signature")


def control_cases():
    cases = {}

    def plant(name):
        def register(action):
            require(name not in cases, f"duplicate control: {name}")
            cases[name] = action
        return register

    def reject_proof(scratch, module, old, mutation, diagnostic):
        path = f"S25Proofs/{module}.lean"
        replace_once(scratch / path, old, mutation)
        expect_failure(("lake", "env", "lean", path), scratch, diagnostic)

    @plant("federation-zero-amount")
    def run(scratch):
        reject_proof(scratch, "Bip143", "i scriptCode f.amount sighashAll", "i scriptCode 0 sighashAll",
                     "f.witnessScript 0 sighashAll")

    @plant("federation-add-charge")
    def run(scratch):
        reject_proof(scratch, "Velocity", "policy.hotMaxWindow - activeSpend",
                     "policy.hotMaxWindow + activeSpend", "could not unify the conclusion of `@Nat.sub_le_sub_left`")

    @plant("federation-insufficient-signers")
    def run(scratch):
        reject_proof(scratch, "Federation", "cfg.policy.threshold ≤ signers.length",
                     "cfg.policy.threshold ≤ signers.length + 1", "omega could not prove the goal")

    @plant("federation-early-eviction")
    def run(scratch):
        replace_once(scratch / "tests/traces/federation.txt", "rollback 151 56", "rollback 149 54")
        expect_failure((".lake/build/bin/fed-trace-replay",), scratch,
                       "replay failed: expired candidate evicted with exposed charge")

    mutants = (
        ("sha-round", "Verifier/SHA256.lean", "0x428a2f98", "0x428a2f99",
         "sha", "vector mismatch: SHA-256 example (0 bytes)"),
        ("single-tag", "Verifier/SHA256.lean", "tagDigest ++ tagDigest ++ message", "tagDigest ++ message",
         "spec", "vector mismatch: WIR-26 digest 1"),
    )
    for name, file, old, new, suite, diagnostic in mutants:
        @plant(name)
        def run(scratch, file=file, old=old, new=new, suite=suite, diagnostic=diagnostic):
            replace_once(scratch / file, old, new)
            command(("lake", "build", "vectors"), scratch)
            expect_failure((sys.executable, "-I", "tests/run_vectors.py", suite), scratch, diagnostic)

    @plant("prefix-only")
    def run(scratch):
        path = scratch / "Verifier/Base58.lean"
        source, marker, rest = path.read_text().partition("  -- An 82-byte value")
        _, next_def, tail = rest.partition("\nprivate def encodeBase58")
        require(bool(marker and next_def), "prefix control anchor missing")
        path.write_text(source + """  let flavor ← if input.startsWith "xpub" then some ExtendedKeyFlavor.xpub
    else if input.startsWith "tpub" then some ExtendedKeyFlavor.tpub else none
  let bytes ← decodeBase58 input
  return { flavor, key := bytes.extract 45 78, chainCode := bytes.extract 13 45,
           depth := bytes[4]!, parentFingerprint := bytes.extract 5 9, childNumber := 0 }
""" + next_def + tail)
        command(("lake", "build", "vectors"), scratch)
        expect_failure((sys.executable, "-I", "tests/run_vectors.py", "bip32"), scratch,
                       "vector mismatch: BIP32 checksum character 1")

    @plant("lock-drift")
    def run(scratch):
        replace_once(scratch / "lake-manifest.json", '"dir": "c"', '"dir": "c/other"')
        expect_failure((sys.executable, "-I", "tools/gate.py"), scratch, "Lake shim configuration drift")
    @plant("flake-lock-drift")
    def run(scratch):
        replace_once(scratch / "flake.nix", NIXPKGS_REV, "0" * 40)
        expect_failure((sys.executable, "-I", "tools/gate.py"), scratch, "nixpkgs revision drift")
    @plant("package-directory-drift")
    def run(scratch):
        config = scratch / "lakefile.toml"
        config.write_text('packagesDir = ".lake/other-packages"\n' + config.read_text())
        expect_failure((sys.executable, "-I", "tools/gate.py"), scratch, "Lake packages directory drift")
    @plant("package-override")
    def run(scratch):
        (scratch / ".lake/package-overrides.json").write_text("[]\n")
        expect_failure((sys.executable, "-I", "tools/gate.py"), scratch, "Lake package overrides are forbidden")
    @plant("alternate-lake-config")
    def run(scratch):
        (scratch / "lakefile.lean").touch()
        expect_failure((sys.executable, "-I", "tools/gate.py"), scratch, "alternate Lake configuration is forbidden")

    @plant("verifier-loads-openssl")
    def run(scratch):
        replace_once(scratch / "lakefile.toml", 'moreLinkArgs = ["-Wl,--as-needed"]\n', "")
        command(("lake", "build", "btc-policy-verify"), scratch)
        try:
            verifier_without_openssl(scratch)
        except GateError as error:
            require("btc-policy-verify loads OpenSSL" in str(error), f"control failed for another reason: {error}")
            print("btc-policy-verify loads OpenSSL", flush=True)
        else:
            raise GateError("planted control passed: verifier-loads-openssl")

    declarations = (
        ("extern", '@[extern "lean_uint32_add"] def controlExtern (a b : UInt32) : UInt32 := a + b',
         "Verifier.controlExtern has an extern attribute"),
        ("axiom", "axiom controlAxiom : True", "Verifier.controlAxiom is a declared axiom"),
        ("proof-gap", "theorem controlProof : False := by sorry", "Verifier.controlProof depends on sorryAx"),
    )
    for name, declaration, diagnostic in declarations:
        @plant(name)
        def run(scratch, declaration=declaration, diagnostic=diagnostic):
            with (scratch / "Verifier.lean").open("a") as root_module:
                root_module.write(f"\nnamespace Verifier\n{declaration}\nend Verifier\n")
            command(("lake", "build", "+Main"), scratch)
            expect_failure(WALK, scratch, diagnostic)

    def own_ctor_idx(name, params, ctors, binders, compiled, proved):
        """A constructor number and its override, declared by the source in the form Lean gives them."""
        return (f"set_option genCtorIdx false in\ninductive {name} {params}| {ctors}\n"
                f"unsafe def {name}.ctorIdx._impl {binders} : Nat := {compiled}\n"
                f"@[implemented_by {name}.ctorIdx._impl] def {name}.ctorIdx {proved}\n")

    def by_cases(name, cases):
        return f"(x : {name}) : Nat :=\n  {name}.casesOn (motive := fun _ => Nat) x {cases}"

    def by_first(name, applied=""):
        kind = f"{name}{applied}"
        return (f"(x : {kind}) : {kind} → Nat :=\n"
                f"  {name}.casesOn (motive := fun _ => {kind} → Nat) x (fun _ => nat_lit 0) (fun _ => nat_lit 1)")

    # The walk accepts one override, Lean's own for `T.ctorIdx`. Each pair after the first is one step from it.
    overrides = {
        "controlSlow": "def controlFast : Nat := 2\n@[implemented_by controlFast] def controlSlow : Nat := 1\n",
        "Rerouted.ctorIdx": "inductive Rerouted | a | b\n"
                            "unsafe def Rerouted.other (x : Rerouted) : Nat := getObjTagNat x\n"
                            "attribute [implemented_by Rerouted.other] Rerouted.ctorIdx\n",
        "WrongNumber.ctorIdx": own_ctor_idx("WrongNumber", "", "a | b", "(x : WrongNumber)", "getObjTagNat x",
                                            by_cases("WrongNumber", "(nat_lit 1) (nat_lit 0)")),
        "WrongBody.ctorIdx": own_ctor_idx("WrongBody", "", "a | b", "(_ : WrongBody)", "nat_lit 7",
                                          by_cases("WrongBody", "(nat_lit 0) (nat_lit 1)")),
        # Stored as `inner` alone, so the compiled body reads 1 where the kernel's is 0.
        "Single.ctorIdx": own_ctor_idx("Single", "", "mk (inner : Rerouted) (h : True)", "(x : Single)",
                                       "getObjTagNat x", by_cases("Single", "(fun _ _ => nat_lit 0)")),
        # Proved about the first of two arguments and compiled from the second, without and with a parameter.
        "Shifted.ctorIdx": own_ctor_idx("Shifted", "", "a | b", "(_ y : Shifted)", "getObjTagNat y",
                                        by_first("Shifted")),
        "Applied.ctorIdx": own_ctor_idx("Applied", "(α : Type) ", "a | b", "(_ y : Applied Nat)",
                                        "getObjTagNat y", by_first("Applied", " Nat")),
    }

    @plant("implemented-by")
    def run(scratch):
        with (scratch / "Verifier.lean").open("a") as root_module:
            root_module.write("\nnamespace Verifier\n" + "".join(overrides.values()) + "end Verifier\n")
        command(("lake", "build", "+Main"), scratch)
        try:
            command(WALK, scratch, capture=True)
        except subprocess.CalledProcessError as error:
            refused = re.findall(r"error: Verifier\.(\S+) has an implemented_by attribute", error.stdout)
            require(error.returncode == 1 and sorted(refused) == sorted(overrides),
                    f"control failed for another reason: {error}\n{error.stdout}")
            print("\n".join(f"refused override: {name}" for name in refused), flush=True)
        else:
            raise GateError("planted control passed: implemented_by")

    # Each leaves a compiled value the kernel does not have. The code generator panics on a body it can
    # compile under a name it takes for another, and exits 0, so that plant leaves it none.
    unproved = {
        "raw is unsafe": "unsafe def raw : Nat := 1",
        "loops is opaque": "partial def loops (n : Nat) : Nat := if n = 0 then 0 else loops (n - 1)",
        "loops._unsafe_rec has the name of a body the compiler takes for another": "",
        "hidden is opaque": "opaque hidden : Nat := 7",
        "started has an init attribute": "def startValue : IO Nat := pure 2\n@[init startValue] def started : Nat := 1",
        "shown._unsafe_rec has the name of a body the compiler takes for another":
            "noncomputable def shown._unsafe_rec : Nat := 99\ndef shown : Nat := 1",
    }

    @plant("unproved-value")
    def run(scratch):
        with (scratch / "Verifier.lean").open("a") as root_module:
            root_module.write("\nnamespace Verifier\n" + "\n".join(unproved.values()) + "\nend Verifier\n")
        command(("lake", "build", "+Main"), scratch)
        try:
            command(WALK, scratch, capture=True)
        except subprocess.CalledProcessError as error:
            refused = re.findall(r"error: Verifier\.(.+)", error.stdout)
            require(error.returncode == 1 and sorted(refused) == sorted(unproved),
                    f"control failed for another reason: {error}\n{error.stdout}")
            print("\n".join(f"refused value: {line}" for line in refused), flush=True)
        else:
            raise GateError("planted control passed: unproved-value")

    controlled = """
def controlFrom : Nat := 7
def controlTo : Nat := 7
theorem controlRewrite : @controlFrom = @controlTo := rfl
"""
    for name, entry in (
        ("local-csimp", "attribute [local /- with /- nested -/ comment -/ csimp] controlRewrite\n"),
        ("local-csimp-by-command",
         "run_cmd Lean.Elab.Command.liftCoreM (Lean.Compiler.CSimp.add ``controlRewrite .local)\n"),
    ):
        @plant(name)
        def run(scratch, entry=entry):
            source = scratch / "Verifier.lean"
            source.write_text("import Lean\n" + source.read_text() + controlled + entry)
            command(("lake", "build", "+Main"), scratch)
            expect_walk_rejection(scratch, "csimp named in Verifier")

    secp_mutants = (
        ("high-s-accepted",
         "    if (secp256k1_ecdsa_signature_normalize(context, NULL, sig))\n        return HIGH_S;\n",
         "", "high-S twin signature check", "expected high-s, got ok"),
        ("lax-der-accepted",
         "    if (length == 0 || !secp256k1_ecdsa_signature_parse_der(context, sig, bytes, length))",
         "    if (length >= 2 && bytes[1] + 2u < length)\n        length = bytes[1] + 2u;\n"
         "    if (length == 0 || !secp256k1_ecdsa_signature_parse_der(context, sig, bytes, length))",
         "trailing byte signature check", "expected not-strict-der, got ok"),
        ("always-verify",
         "        status = secp256k1_ecdsa_verify(context, &sig, lean_sarray_cptr(digest), &point)\n"
         "            ? OK : VERIFY_FAILED;",
         "        status = OK;", "flipped R bit", "expected verify-failed, got ok"),
    )
    for name, old, new, case, mismatch in secp_mutants:
        @plant(name)
        def run(scratch, old=old, new=new, case=case, mismatch=mismatch):
            replace_once(scratch / "c/secp.c", old, new)
            command(("lake", "build", "secpVectors"), scratch)
            expect_failure((sys.executable, "-I", "tests/run_secp_vectors.py", case),
                           scratch, f"secp mismatch: {case}: {mismatch}")
    reader_controls(plant)
    for group in VALIDATOR_CONTROL_GROUPS:
        group(plant)
    record_controls(plant)

    @plant("unchecked-stdout")
    def run(scratch):
        replace_once(scratch / "Main.lean", "  let flushed ← stream.flush.toBaseIO\n",
                     "  let flushed : Except IO.Error Unit := .ok ()\n")
        command(("lake", "build", "btc-policy-verify"), scratch)
        expect_failure((sys.executable, "-I", "tests/run_reader_cases.py", "--cli", "stdout-full"),
                       scratch, "CLI mismatch: stdout-full: expected exit 1, got 0")
    registry_controls(plant)
    node_controls(plant)
    node_record_controls(plant)

    return cases


def git(root, *args, own_index=False):
    environment = None
    if own_index:
        environment = os.environ.copy()
        for variable in COMPARISON_GIT_ENV:
            environment.pop(variable, None)
    return subprocess.check_output(("git", "--no-optional-locks", *args), cwd=root, env=environment,
                                   stderr=subprocess.PIPE)


def git_paths(root, *args):
    return {os.fsdecode(path) for path in git(root, *args).split(b"\0") if path}


def tracked_paths(root):
    return git_paths(root, "ls-files", "-z", "--cached")


def glob_matches(pattern, path):
    """Match slash-separated segments. A whole ** segment consumes zero or more."""
    def match(parts, remaining):
        if not parts:
            return not remaining
        first, *rest = parts
        if first == "**":
            return any(match(rest, remaining[index:]) for index in range(len(remaining) + 1))
        return bool(remaining) and fnmatchcase(remaining[0], first) and match(rest, remaining[1:])

    return match(pattern.split("/"), path.split("/"))


def registry_entries(root):
    data = tomllib.loads((root / REGISTRY).read_text(encoding="utf-8"))
    require(set(data) == {"entry"} and isinstance(data["entry"], list), "registry: expected [[entry]] tables")
    entries = data["entry"]
    allowed = {"patterns", "targets", "checks", "cases", "controls", "smoke", "full", "functions", "optional"}
    for index, entry in enumerate(entries, 1):
        where = f"registry entry {index}"
        require(isinstance(entry, dict) and set(entry) <= allowed and entry.get("patterns"),
                f"{where}: missing patterns or unknown field")
        require("functions" not in entry or ("full" not in entry and entry["functions"]),
                f"{where}: functions needs a nonempty list and no full reason")
        for key in ("patterns", "targets", "checks", "cases", "controls", "functions"):
            if key in entry:
                require(isinstance(entry[key], list) and all(isinstance(value, str) and value for value in entry[key]),
                        f"{where}: {key} must be a list of nonempty strings")
        for pattern in entry["patterns"]:
            require(all(part not in {"", ".", ".."} and ("**" not in part or part == "**")
                        for part in pattern.split("/")), f"{where}: invalid pattern: {pattern}")
        for key in ("smoke", "optional"):
            require(isinstance(entry.get(key, False), bool), f"{where}: {key} must be boolean")
        if "full" in entry:
            require(isinstance(entry["full"], str) and entry["full"].strip(), f"{where}: full needs a reason")
    return entries


def registry_matches(entries, path):
    return (entry for entry in entries if any(glob_matches(pattern, path) for pattern in entry["patterns"]))


C_HEADER = re.compile(r"[A-Za-z_]")
C_ATTRIBUTE = re.compile(r"__attribute__\s*\(\(.*?\)\)")
C_NAME = re.compile(r"([A-Za-z_]\w*)\s*\(")


def c_functions(text):
    """Map each top-level C function to its 1-based line span, in the shim's layout: a header line starting at
    column 0 that holds the name and its opening parenthesis, a line holding only `{`, and the body through the next
    line holding only `}`. None when the text does not follow that layout."""
    spans, header, opened = {}, None, None
    for number, line in enumerate(text.splitlines(), 1):
        if opened is not None:
            if line == "{":
                return None
            if line == "}":
                spans[name] = (header, number)
                header = opened = None
            continue
        if line == "{":
            match = header and C_NAME.search(C_ATTRIBUTE.sub("", header_text))
            if not match or match.group(1) in spans:
                return None
            name, opened = match.group(1), number
        elif line == "}":
            return None
        elif C_HEADER.match(line) and "(" in line and not line.rstrip().endswith(";"):
            header, header_text = number, line
    return None if opened is not None else spans


def c_function_changes(old, new):
    """The functions whose lines differ between two versions of a C file, and whether any changed line other than a
    blank one lies outside every function. None when either version does not follow the layout `c_functions`
    reads."""
    before, after = c_functions(old), c_functions(new)
    if before is None or after is None:
        return None
    old_lines, new_lines = old.splitlines(), new.splitlines()

    def owners(spans, lines, first, last):
        for number in range(first + 1, last + 1):
            name = next((name for name, (start, end) in spans.items() if start <= number <= end), None)
            if name or lines[number - 1].strip():
                yield name

    touched, outside = set(), False
    matcher = difflib.SequenceMatcher(None, old_lines, new_lines, autojunk=False)
    for tag, first, last, start, end in matcher.get_opcodes():
        if tag == "equal":
            continue
        found = [*owners(before, old_lines, first, last), *owners(after, new_lines, start, end)]
        touched.update(name for name in found if name)
        outside = outside or None in found
    return touched, outside


def file_function_changes(old_file, new_file):
    try:
        return c_function_changes(old_file.read_text(encoding="utf-8"), new_file.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError):
        return None


def quick_c_function_changes(root, base, path):
    """Preserve changes at each boundary used for quick's path selection."""
    versions = [git(root, "show", f"{revision}:{path}").decode("utf-8")
                for revision in (base, "HEAD", "")]
    versions.append((root / path).read_text(encoding="utf-8"))
    touched, outside = set(), False
    for old, new in zip(versions, versions[1:]):
        changes = c_function_changes(old, new)
        if changes is None:
            return None
        touched.update(changes[0])
        outside = outside or changes[1]
    return touched, outside


def narrowed_out(entry, changes):
    """True when a function-scoped entry's functions are all unchanged and nothing outside a function changed."""
    return "functions" in entry and changes is not None and not changes[1] and not changes[0] & set(entry["functions"])


def case_inventory(root):
    return {
        "reader": set(json.loads((root / "tests/reader_sets/cases.json").read_bytes())),
        "validator": set(json.loads((root / "tests/validator_cases/cases.json").read_bytes())),
    }


def registry_case(selector, suites):
    suite, _, name = selector.partition(":")
    require(suite in suites and name, f"registry: unknown case: {selector}")
    return suite, suites[suite] if name == "*" else {name}


def registry_check(root, *, working_tree=False):
    entries, paths, suites = registry_entries(root), tracked_paths(root), case_inventory(root)
    scope = "tracked"
    if working_tree:
        paths.update(git_paths(root, "ls-files", "-z", "--others", "--exclude-standard"))
        paths = {path for path in paths if file_mode(root / path) is not None}
        scope = "working-tree"
    targets = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
    targets = {target["name"] for kind in ("lean_lib", "lean_exe", "extern_lib") for target in targets.get(kind, ())}
    names = set(control_cases())
    matched, registered = set(), set()
    covered = {suite: set() for suite in suites}
    problems = []
    for entry in entries:
        entry_paths = set()
        for pattern in entry["patterns"]:
            found = {path for path in paths if glob_matches(pattern, path)}
            if not found and not entry.get("optional"):
                problems.append(f"registry: pattern matches no {scope} file: {pattern}")
            entry_paths.update(found)
        matched.update(entry_paths)
        registered.update(entry.get("controls", ()))
        for path in sorted(entry_paths) if "functions" in entry else ():
            # A function-scoped entry narrows quick only; its path must still send the change to the full gate.
            if not path.endswith(".c") or not any("full" in other for other in registry_matches(entries, path)):
                problems.append(f"registry: functions need a C file that requires the full gate: {path}")
                continue
            spans = c_functions((root / path).read_text(encoding="utf-8"))
            if spans is None:
                problems.append(f"registry: unreadable function layout: {path}")
                continue
            problems.extend(f"registry: unknown function: {name} in {path}"
                            for name in entry["functions"] if name not in spans)
        for key, valid in (("targets", targets), ("checks", QUICK_CHECKS.keys()), ("controls", names)):
            for value in sorted(set(entry.get(key, ())) - valid):
                problems.append(f"registry: unknown {key[:-1]}: {value}")
        for selector in entry.get("cases", ()):
            try:
                suite, selected = registry_case(selector, suites)
            except GateError as error:
                problems.append(str(error))
                continue
            problems.extend(f"registry: unknown case: {suite}:{name}" for name in sorted(selected - suites[suite]))
            covered[suite].update(selected)
    problems.extend(f"registry: unmapped {scope} file: {path}" for path in sorted(paths - matched))
    for path in sorted(paths):
        owners = list(registry_matches(entries, path))
        if re.match(r"(S25(Core|Proofs|Exhibits)(/|\.lean$)|tools/s25_)", path) and \
                not any("full" in entry and "controls" not in entry for entry in owners):
            problems.append(f"registry: S25 source does not require the full gate: {path}")
        selected = {name for entry in owners if "full" not in entry for name in entry.get("checks", ())}
        if path.startswith("S25Core/") and not {"s25-agreement", "s25-state"} <= selected:
            problems.append(f"registry: S25 core source selects no node checks: {path}")
    for suite, cases in suites.items():
        problems.extend(f"registry: unmapped case: {suite}:{name}" for name in sorted(cases - covered[suite]))
    problems.extend(f"registry: unmapped control: {name}" for name in sorted(names - registered))
    require(not problems, "\n".join(problems))
    print(f"registry: {len(paths)} {scope} files, {sum(map(len, suites.values()))} cases, {len(names)} controls",
          flush=True)


def file_mode(path):
    try:
        return path.lstat().st_mode
    except (FileNotFoundError, NotADirectoryError):
        return None


def same_plant_file(source, planted, planted_mode):
    source_mode = file_mode(source)
    if planted_mode is None or source_mode is None:
        return planted_mode == source_mode
    if stat.S_IFMT(planted_mode) != stat.S_IFMT(source_mode):
        return False
    if stat.S_ISLNK(planted_mode):
        return os.readlink(source) == os.readlink(planted)
    return (stat.S_ISREG(planted_mode) and bool(source_mode & stat.S_IXUSR) == bool(planted_mode & stat.S_IXUSR)
            and filecmp.cmp(source, planted, shallow=False))


def check_plant_mapping(root, scratch, name, copied):
    entries = registry_entries(root)
    missing = []
    for path, was_copied in copied.items():
        mode = file_mode(scratch / path)
        if not was_copied and mode is None:
            continue
        if same_plant_file(root / path, scratch / path, mode):
            continue
        owners = [entry for entry in registry_matches(entries, path) if name in entry.get("controls", ())]
        if not owners:
            missing.append(f"registry: control {name} modifies unmapped file: {path}")
        elif all("functions" in entry for entry in owners):
            # Quick selects a function-scoped control only when its functions change, so its plant must stay inside them.
            functions = set().union(*(entry["functions"] for entry in owners))
            changes = file_function_changes(root / path, scratch / path)
            if changes is None:
                missing.append(f"registry: control {name} modifies {path} outside its registered functions: "
                               "unreadable function layout")
            elif changes[1] or not changes[0] <= functions:
                found = sorted(changes[0] - functions) + (["code outside a function"] if changes[1] else [])
                missing.append(f"registry: control {name} modifies {path} outside its registered functions: "
                               f"{', '.join(found)}")
    require(not missing, "\n".join(sorted(missing)))


def registry_controls(plant):
    checker = (sys.executable, "-I", "tools/gate.py", "--registry")

    @plant("registry-unmapped-file")
    def run(scratch):
        name = "unmapped-control-input"
        (scratch / name).touch()
        git(scratch, "add", "--", name, own_index=True)
        expect_failure(checker, scratch, f"registry: unmapped tracked file: {name}")

    @plant("registry-empty-pattern")
    def run(scratch):
        with (scratch / REGISTRY).open("a", encoding="utf-8") as registry:
            registry.write('\n[[entry]]\npatterns = ["unused-control-pattern"]\n')
        expect_failure(checker, scratch, "registry: pattern matches no tracked file: unused-control-pattern")

    @plant("registry-unmapped-control")
    def run(scratch):
        replace_once(scratch / REGISTRY, '"registry-unmapped-file",', "")
        expect_failure(checker, scratch, "registry: unmapped control: registry-unmapped-file")

    @plant("registry-unmapped-plant")
    def run(scratch):
        path = "README.md"
        with TemporaryDirectory(dir=scratch) as directory:
            planted = Path(directory)
            (planted / path).write_text("changed\n", encoding="utf-8")
            diagnostic = f"registry: control registry-unmapped-plant modifies unmapped file: {path}"
            try:
                check_plant_mapping(scratch, planted, "registry-unmapped-plant", {path: True})
            except GateError as error:
                require(str(error) == diagnostic, f"plant mapping control failed for another reason: {error}")
                print(error, flush=True)
            else:
                raise GateError(f"planted control passed: {diagnostic}")

    @plant("registry-unknown-function")
    def run(scratch):
        with (scratch / REGISTRY).open("a", encoding="utf-8") as registry:
            registry.write('\n[[entry]]\npatterns = ["c/secp.c"]\nfunctions = ["unknown_control_function"]\n')
        expect_failure(checker, scratch, "registry: unknown function: unknown_control_function in c/secp.c")

    @plant("registry-function-mismatch")
    def run(scratch):
        # The tweak-length plant's change, attributed to a control registered for another function.
        path = "c/secp.c"
        with TemporaryDirectory(dir=scratch) as directory:
            planted = Path(directory)
            (planted / "c").mkdir()
            source = (scratch / path).read_text(encoding="utf-8")
            anchor = "    if (lean_sarray_size(tweak) != 32) {"
            require(source.count(anchor) == 1, "function mismatch control anchor must occur once in secp.c")
            (planted / path).write_text(source.replace(anchor, "    if (0) {"), encoding="utf-8")
            diagnostic = ("registry: control high-s-accepted modifies c/secp.c outside its registered functions: "
                          "verifier_secp_tweak_add")
            try:
                check_plant_mapping(scratch, planted, "high-s-accepted", {path: True})
            except GateError as error:
                require(str(error) == diagnostic, f"function mismatch control failed for another reason: {error}")
                print(error, flush=True)
            else:
                raise GateError(f"planted control passed: {diagnostic}")


    @plant("registry-s25-skips-full-gate")
    def run(scratch):
        replace_once(scratch / REGISTRY, '"S25Exhibits/**", "tools/s25_*.py"]\nfull =', '"tools/s25_*.py"]\nfull =')
        expect_failure(checker, scratch, "registry: S25 source does not require the full gate: S25Exhibits/Boundaries.lean")

    @plant("quick-deadline-unreachable")
    def run(scratch):
        replace_once(scratch / "tools/gate.py", "QUICK_SECONDS = 108\n", "QUICK_SECONDS = 120\n")
        expect_gate_error(lambda: quick_deadline_cleanup(scratch),
                          "quick deadline did not report before its launcher's limit (exit ")

    @plant("quick-measure-orphans")
    def run(scratch):
        replace_once(scratch / "tools/measure_quick.py", "os.killpg(process.pid, sent)", "os.kill(process.pid, sent)")
        expect_gate_error(lambda: quick_deadline_cleanup(scratch), "quick measurement left a process")


def expect_gate_error(check, diagnostic):
    try:
        check()
    except GateError as error:
        require(diagnostic in str(error), f"control failed for another reason: {error}")
        print(error, flush=True)
    else:
        raise GateError(f"planted control passed: {diagnostic}")


def controls(root, names):
    cpus = sorted(os.sched_getaffinity(0))[:8]
    jobs = min(2, len(cpus))
    lanes = [cpus[i:i + jobs] for i in range(0, len(cpus), jobs)]
    logs = Lock()
    print(f"controls: {len(lanes)} workers, at most {jobs} Lean threads and CPUs per worker",
          flush=True)

    def run_lane(lane, assigned):
        failures = []
        for name in assigned:
            mask = ",".join(map(str, lane))
            result = subprocess.run(
                ("taskset", "--cpu-list", mask, sys.executable, "-I", "tools/gate.py",
                 "--control", name),
                cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                env=os.environ | {"LEAN_NUM_THREADS": str(len(lane))},
            )
            with logs:
                print(f"--- {name} ---\n{result.stdout}", end="", flush=True)
            if result.returncode:
                failures.append(name)
        return failures

    with ThreadPoolExecutor(max_workers=len(lanes)) as pool:
        pending = [pool.submit(run_lane, lane, list(names)[index::len(lanes)])
                   for index, lane in enumerate(lanes)]
        failures = [name for outcome in pending for name in outcome.result()]
    require(not failures, f"failed controls: {', '.join(failures)}")
    print(f"controls: {len(names)} planted failures caught", flush=True)


def run_stage(root, name, action):
    with stage(name):
        action(root)


def run_parallel_checks(root, checks):
    with ThreadPoolExecutor(max_workers=6) as pool:
        lanes = [(name, pool.submit(run_stage, root, name, action)) for name, action in checks]
        failures = []
        for name, pending in lanes:
            try:
                pending.result()
            except (GateError, subprocess.CalledProcessError, OSError, ValueError, KeyError) as error:
                report_error(error)
                failures.append(name)
        require(not failures, f"failed gate stages: {', '.join(failures)}")


def node_control_stage(root):
    controls(root, [name for name in control_cases() if name in NODE_CONTROLS])


def command_stage(*args):
    return lambda root: command(args, root)


STALLED_WORKER = """\
import os, pathlib, runpy, signal, subprocess, sys, time
if sys.argv[1] == "quick":
    gate = runpy.run_path({gate!r})
    gate["quick"].__globals__["QUICK_SECONDS"] = {seconds}
    sys.exit(gate["quick"](pathlib.Path.cwd(), sys.argv[3], None))
signal.signal(signal.SIGTERM, signal.SIG_IGN)
child = subprocess.Popen(("sleep", "60"))
pathlib.Path("worker-pids").write_text(f"{{os.getpid()}} {{child.pid}}")
copies = pathlib.Path(os.environ["TMPDIR"], "control-stalled/.lake")
copies.mkdir(parents=True)
(copies / "copy").touch()
print("stalled: start", flush=True)
time.sleep(60)
"""


def process_gone(pid):
    try:
        return Path(f"/proc/{pid}/stat").read_text().rpartition(")")[2].split()[0] == "Z"
    except (FileNotFoundError, ProcessLookupError):
        return True


def require_stopped(file, diagnostic):
    pids = [int(pid) for pid in file.read_text().split()]
    deadline = time.monotonic() + 2
    while not all(map(process_gone, pids)) and time.monotonic() < deadline:
        time.sleep(0.05)
    left = [pid for pid in pids if not process_gone(pid)]
    for pid in left:
        os.kill(pid, signal.SIGKILL)
    require(not left, diagnostic)


def quick_deadline_cleanup(root):
    """Run the real launcher over a worker that ignores SIGTERM, with both limits cut by the same
    amount and a slow shell entry, then the measurement over a launcher that never returns. The time left
    lets the worker start on a loaded machine."""
    launcher = (root / "tools/gate.sh").read_text()
    outer = re.search(r" --kill-after=2s (\d+)s nix develop ", launcher)
    require(outer, "quick launcher has no outer limit")
    cut = int(outer[1]) - 36
    with TemporaryDirectory(prefix="quick-deadline-", dir=os.environ.get("TMPDIR") or root / ".lake") as folder:
        fixture = Path(folder)
        for name in ("tools", "scratch", "bin"):
            (fixture / name).mkdir()
        gitdir = git(ROOT, "rev-parse", "--absolute-git-dir").decode().strip()
        (fixture / ".git").write_text(f"gitdir: {gitdir}\n")
        real = str(root / "tools/gate.py")
        seconds = runpy.run_path(real)["QUICK_SECONDS"] - cut
        (fixture / "tools/gate.py").write_text(STALLED_WORKER.format(gate=real, seconds=seconds))
        (fixture / "tools/gate.sh").write_text(launcher.replace(f"{outer[1]}s nix", "36s nix"))
        (fixture / "bin/nix").write_text('#!/bin/sh\nsleep 2\nshift 3\nexec "$@"\n')
        (fixture / "bin/nix").chmod(0o755)
        environment = os.environ | {"TMPDIR": str(fixture / "scratch"),
                                    "PATH": f"{fixture / 'bin'}:{os.environ['PATH']}"}
        with (fixture / "output").open("w+") as output:
            code = subprocess.run(("bash", "tools/gate.sh", "quick", "--base", "HEAD"), cwd=fixture,
                                  stdout=output, stderr=output, timeout=50, env=environment).returncode
            output.seek(0)
            printed = output.read()
        require_stopped(fixture / "worker-pids", "quick deadline left a process")
        require(code == 1 and f"quick: exceeded {seconds}s" in printed
                and (stalled := re.search(r"^stalled: FAIL in (\S+)s$", printed, re.M))
                and re.search(r"^quick: FAIL in \S+s \(exit 1\)$", printed, re.M),
                f"quick deadline did not report before its launcher's limit (exit {code})")
        # The two seconds of shell entry come out of the stage's time, and stopping it adds one.
        require(float(stalled[1]) < seconds, "quick deadline did not count the shell entry")
        require(not any((fixture / "scratch").iterdir()), "quick deadline left scratch files")

        bounded = runpy.run_path(str(root / "tools/measure_quick.py"))["run_bounded"]
        stuck = "trap '' TERM; sleep 60 & echo $$ $! > measured-pids; wait; wait"
        require(bounded(("bash", "-c", stuck), fixture, 1, grace=1) is None, "quick measurement missed its deadline")
        require_stopped(fixture / "measured-pids", "quick measurement left a process")


def vectors(root):
    command((sys.executable, "-I", "tests/run_vectors.py"), root)
    linked_library(root)
    command((sys.executable, "-I", "tests/run_secp_vectors.py"), root)


def gate_cpus():
    cpus = sorted(os.sched_getaffinity(0))
    cores = {}
    for cpu in cpus:
        topology = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")
        try:
            siblings = topology.read_text().strip()
        except OSError:
            siblings = str(cpu)
        cores.setdefault(siblings, cpu)
    first = list(cores.values())
    return (first + [cpu for cpu in cpus if cpu not in first])[:8]


CHECKS = (
    ("s25", command_stage(sys.executable, "-I", "tools/s25_gate.py")),
    ("walk", walk),
    ("replay", command_stage("lake", "env", "leanchecker", "--fresh", "Main")),
    ("validator-cases", command_stage(sys.executable, "-I", "tests/run_validator_cases.py")),
    ("tests", vectors),
    ("reader-cases", command_stage(sys.executable, "-I", "tests/run_reader_cases.py")),
    ("cli-cases", command_stage(sys.executable, "-I", "tests/run_reader_cases.py", "--cli")),
    ("derivation-vectors", command_stage(sys.executable, "-IB", "tests/run_derivation_vectors.py")),
    ("validator-record", validator_record),
    ("derivation-fixtures", derivation_fixtures),
    ("reader-fixtures", reader_fixtures),
    ("validator-fixtures", validator_fixtures),
    ("registry", registry_check),
    ("quick-deadline-cleanup", quick_deadline_cleanup),
)


def ceremony_command(evidence):
    return (sys.executable, "-I", "tests/node/ceremony.py", evidence, "--allow-weak-kdf", "--tmpfs-prefix",
            os.environ.get("BTC_POLICY_TEST_TMPFS_PREFIX", "btc-policy-vault-"))


def node_config_command(evidence):
    return (*ceremony_command(evidence), "--node-test", ".lake/build/bin/node-test")


def scalar_boundary_command():
    return (sys.executable, "-I", "tests/node/kdf_vectors.py", ".lake/build/bin/node-test", "--scalar-only")


def key_heap_command():
    return (sys.executable, "-I", "tests/node/scan_key_heap.py", ".lake/build/bin/node-test")


def key_probe(binary):
    return ("unshare", "--user", "--map-root-user", *key_heap_command()[:-1], f".lake/build/bin/{binary}")


def node_config(root):
    command((".lake/build/bin/node-test", "config-wipes"), root)
    with TemporaryDirectory(prefix="node-config-", dir=os.environ.get("TMPDIR") or root / ".lake") as folder:
        command(node_config_command(Path(folder) / "evidence"), root)
    command(scalar_boundary_command(), root)


def kdf_vector_command(folder):
    return (sys.executable, "-I", "tests/node/kdf_vectors.py", ".lake/build/bin/node-test", folder,
            "--protocol-vectors", "tests/vectors/protocol-vectors.json")


def node_kdf_vectors(root):
    command(kdf_vector_command(os.environ.get("TMPDIR") or root / ".lake"), root)


def node_signature_stack(root):
    prefix = Path(command(("lean", "--print-prefix"), root, capture=True).strip())
    library = os.environ["SECP256K1_LIB"]
    with TemporaryDirectory(prefix="node-signature-stack-", dir=os.environ.get("TMPDIR") or root / ".lake") as folder:
        binary = Path(folder) / "signature-stack"
        command(("cc", "-std=c11", "-fPIC", "-Wall", "-Wextra", "-Werror", "-DNDEBUG",
                 "-DNODE_SIGNATURE_STACK_TEST", "-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections",
                 f"-I{prefix / 'include'}", f"-I{os.environ['SECP256K1_INCLUDE']}",
                 f"-L{library}", f"-Wl,-rpath,{library}", "c/node.c", "-lsecp256k1", "-pthread", "-o", binary), root)
        command((binary,), root)


NODE_CHECKS = (
    ("s25-state", command_stage(".lake/build/bin/node-test", "s25-state")),
    ("s25-ingress", command_stage(sys.executable, "-IB", "tests/s25_ingress.py")),
    ("node-signature-stack", node_signature_stack),
    ("node-lifecycle", command_stage(sys.executable, "-I", "tests/node/lifecycle.py")),
    ("node-connection-limits", command_stage(sys.executable, "-I", "tests/node/lifecycle.py",
                                            "--only", "connection-limits")),
    ("revision-five", command_stage(sys.executable, "-IB", "tests/revision_five.py")),
    ("node-backend", command_stage(sys.executable, "-I", "tests/node/backend.py")),
    ("node-tls", command_stage(sys.executable, "-I", "tests/node/tls_checks.py")),
    ("node-walk", node_walk),
    ("node-replay", command_stage("lake", "env", "leanchecker", "--fresh", "Node.Main")),
    ("node-config", node_config),
    ("node-kdf-vectors", node_kdf_vectors),
    ("node-key-heap", lambda root: command(key_heap_command(), root)),
    ("node-smoke", node_smoke),
    ("node-setup", command_stage(sys.executable, "-I", "tests/node/setup_checks.py")),
    ("node-kit", command_stage(sys.executable, "-I", "tests/node/kit.py")),
    ("node-plan", command_stage(sys.executable, "-I", "tests/node/plan.py", ".lake/build/bin")),
    ("node-hardware", command_stage(sys.executable, "-I", "tests/node/hardware.py")),
    ("operator-walk", operator_walk),
    ("operator-replay", command_stage("lake", "env", "leanchecker", "--fresh", "Operator.Main")),
    ("node-elf", command_stage(sys.executable, "-I", "tools/node_elf.py", ".lake/build/bin",
                              "--test", ".lake/build/bin/node-test")),
    ("node-record", command_stage(sys.executable, "-I", "tools/check_node_record.py")),
    ("pilot-kit", command_stage(sys.executable, "-I", "tests/pilot_kit.py")),
)
QUICK_CHECKS = {name: action for name, action in CHECKS + NODE_CHECKS
                if name not in {"walk", "replay", "node-walk", "node-replay", "node-kdf-vectors",
                                "operator-walk", "operator-replay"}}
QUICK_CHECKS["fed-replay"] = command_stage(".lake/build/bin/fed-trace-replay")
QUICK_CHECKS["s25-agreement"] = command_stage("lake", "build", "Node.S25Agreement")
QUICK_CHECKS["s25-partials"] = command_stage(sys.executable, "-IB", "tests/s25_ingress.py", "--partial-unit")
QUICK_CHECKS["s25-ingress"] = command_stage(sys.executable, "-IB", "tests/s25_ingress.py", "--unit")
QUICK_CHECKS["s25-assembly"] = command_stage(sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-unit")
QUICK_CHECKS["s25-handoff"] = command_stage(sys.executable, "-IB", "tests/s25_ingress.py", "--handoff-race")
QUICK_CHECKS["s25-operator"] = command_stage(sys.executable, "-IB", "tests/s25_ingress.py",
                                             "--handoff-operator-impostor")
QUICK_CHECKS["s25-relay"] = command_stage(sys.executable, "-IB", "tests/s25_ingress.py", "--relay-busy")
QUICK_CHECKS["s25-partial-schedule"] = command_stage(sys.executable, "-IB", "tests/s25_ingress.py",
                                                     "--partial-schedule")


def control_definitions(source):
    """Separate standalone literal plants without importing the base gate."""
    tree = ast.parse(source)
    plants = {}
    factories = {"control_cases", "destination_controls",
                 "derivation_controls", "record_controls", "registry_controls", "node_controls",
                 "node_record_controls"}
    for node in tree.body:
        if not isinstance(node, ast.FunctionDef) or node.name not in factories:
            continue
        body = []
        for item in node.body:
            if isinstance(item, ast.FunctionDef) and item.name == "run" and len(item.decorator_list) == 1:
                decorator, = item.decorator_list
                if (isinstance(decorator, ast.Call) and isinstance(decorator.func, ast.Name)
                        and decorator.func.id == "plant" and not decorator.keywords and len(decorator.args) == 1
                        and isinstance(decorator.args[0], ast.Constant) and isinstance(decorator.args[0].value, str)):
                    name = decorator.args[0].value
                    require(name not in plants, f"duplicate literal plant: {name}")
                    plants[name] = (node.name, len(body), ast.dump(item))
                    continue
            body.append(item)
        node.body = body
    return tree, plants


def omit_new_control_members(tree, added):
    """Allow additions to the static control groups only for newly declared plants."""
    groups = {"RECORD_CONTROLS", "NODE_CONTROLS"}
    for statement in tree.body:
        if not isinstance(statement, ast.Assign) or len(statement.targets) != 1:
            continue
        target, = statement.targets
        if not isinstance(target, ast.Name) or target.id not in groups:
            continue
        members = statement.value
        if isinstance(members, ast.BinOp) and isinstance(members.op, ast.BitOr):
            members = members.left
        if isinstance(members, ast.Set):
            members.elts = [item for item in members.elts
                            if not (isinstance(item, ast.Constant) and isinstance(item.value, str)
                                    and item.value in added)]


def gate_control_changes(root, base):
    try:
        before, old = control_definitions(git(root, "show", f"{base}:tools/gate.py"))
        after, new = control_definitions((root / "tools/gate.py").read_bytes())
    except (subprocess.CalledProcessError, OSError, SyntaxError):
        return set(), True
    changed = {name for name, definition in new.items() if definition != old.get(name)}
    omit_new_control_members(after, new.keys() - old.keys())
    needs_full = ast.dump(before) != ast.dump(after) or bool(old.keys() - new.keys()) or not changed
    return changed, needs_full


def limited_cpus():
    cpus = gate_cpus()
    os.sched_setaffinity(0, cpus)
    os.environ["LEAN_NUM_THREADS"] = str(len(cpus))


def verifier_smoke(directory, suites):
    executable = directory / "btc-policy-verify"
    if suites["reader"]:
        runner = runpy.run_path(str(ROOT / "tests/run_reader_cases.py"))
        run_cli = runner["run_cli"]
        run_cli.__globals__["EXE"] = executable
        cases = json.loads((ROOT / "tests/reader_sets/cases.json").read_bytes())
        if suites["reader"] == set(cases):
            run_cli(cases, None)
        else:
            for name in sorted(suites["reader"]):
                run_cli(cases, name)
    if suites["validator"]:
        runner = runpy.run_path(str(ROOT / "tests/run_validator_cases.py"))
        compare_cli = runner["compare_cli"]
        compare_cli.__globals__["EXE"] = executable
        fixtures = ROOT / "tests/validator_cases"
        cases = json.loads((fixtures / "cases.json").read_bytes())
        scratch = directory / "requests"
        scratch.mkdir()
        for name in sorted(suites["validator"]):
            case = runner["request_case"](name, cases[name], fixtures, ROOT / "tests/reader_sets", scratch)
            compare_cli(name, case)
        print(f"installed validator cases: {len(suites['validator'])} passed", flush=True)


def installed_smoke(root, suites):
    with TemporaryDirectory(prefix="gate-smoke-", dir=os.environ.get("TMPDIR") or root / ".lake") as directory:
        folder = Path(directory)
        unrelated = folder / "cwd"
        unrelated.mkdir()
        if suites["reader"] or suites["validator"]:
            command(("install", "-m", "0755", root / ".lake/build/bin/btc-policy-verify", folder), root)
            command((sys.executable, "-I", root / "tools/gate.py", "--verifier-smoke", folder,
                     json.dumps({suite: sorted(names) for suite, names in suites.items()})), unrelated)


def quick_start():
    """The launcher's start on this process's monotonic clock, or now without a launcher."""
    now, launched = time.monotonic(), os.environ.get("QUICK_STARTED", "")
    return now - min(QUICK_SECONDS, max(0, time.time() - int(launched))) if launched.isdecimal() else now


def quick(root, base, parser):
    started = quick_start()
    try:
        base = git(root, "rev-parse", "--verify", "--end-of-options", f"{base}^{{commit}}").decode().strip()
    except subprocess.CalledProcessError:
        parser.error("--base must name a commit")
    args = (sys.executable, "-I", root / "tools/gate.py", "--quick-worker", base)
    pending = {}

    def stream(output):
        for line in output:
            print(line, end="", flush=True)
            name, _, message = line.rstrip("\r\n").partition(": ")
            if message == "start":
                pending[name] = time.monotonic()
            elif message.startswith(("PASS in ", "FAIL in ")):
                pending.pop(name, None)

    def terminate(_signum, _frame):
        raise SystemExit(143)

    previous = signal.signal(signal.SIGTERM, terminate)
    try:
        scratch_root = os.environ.get("TMPDIR") or root / ".lake"
        Path(scratch_root).mkdir(exist_ok=True)
        with TemporaryDirectory(prefix="quick-", dir=scratch_root) as scratch, subprocess.Popen(
            args, cwd=root, start_new_session=True, stdout=subprocess.PIPE, text=True, errors="replace",
            env=os.environ | {"TMPDIR": scratch},
        ) as worker:
            reader = Thread(target=stream, args=(worker.stdout,))
            reader.start()
            try:
                code = worker.wait(timeout=max(0, QUICK_SECONDS - (time.monotonic() - started)))
            except subprocess.TimeoutExpired:
                stop_quick_worker(worker)
                code = 1
                print(f"quick: exceeded {QUICK_SECONDS}s; run the full gate before landing", flush=True)
            except BaseException:
                stop_quick_worker(worker)
                raise
            finally:
                reader.join()
        for name, when in pending.items():
            print(f"{name}: FAIL in {time.monotonic() - when:.3f}s", flush=True)
        return quick_total(started, code if code in (0, 1, 3) else 1)
    finally:
        signal.signal(signal.SIGTERM, previous)


def stop_quick_worker(worker):
    # A second request to stop must not cut this short: it would leave the worker running.
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    try:
        os.killpg(worker.pid, signal.SIGTERM)
    except ProcessLookupError:
        return
    try:
        worker.wait(timeout=1)
    except subprocess.TimeoutExpired:
        pass
    try:
        os.killpg(worker.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    worker.wait()


def quick_worker(root, base):
    try:
        return quick_checks(root, base)
    except (GateError, subprocess.CalledProcessError, OSError, ValueError, KeyError) as error:
        report_error(error)
        return 1


def quick_checks(root, base):
    diff = ("diff", "--name-only", "-z", "--no-renames", "--no-ext-diff", "--ignore-submodules=none")
    paths = git_paths(root, *diff, base, "HEAD", "--")
    paths.update(git_paths(root, *diff, "--cached", "HEAD", "--"))
    paths.update(git_paths(root, *diff, "--"))
    paths.update(git_paths(root, "ls-files", "-z", "--others", "--exclude-standard"))
    if not paths:
        print("quick: nothing changed", flush=True)
        return 0

    registry, checks = registry_entries(root), QUICK_CHECKS.copy()
    checks["registry"] = lambda current: registry_check(current, working_tree=True)
    checks["s25"] = command_stage("lake", "build", *S25_ROOTS)
    matches = {path: list(registry_matches(registry, path)) for path in sorted(paths)}
    removed = {path for path in paths if file_mode(root / path) is None}
    unmapped = [path for path, entries in matches.items() if not entries and path not in removed]
    if unmapped:
        print("UNMAPPED: run the full gate before landing", flush=True)
        for path in unmapped:
            print(f"  {path!r}", flush=True)
    suites = case_inventory(root)
    selected = {suite: set() for suite in suites}
    smoke = {suite: set() for suite in suites}
    targets, names, steps = set(), set(), set()
    if removed:
        steps.add("registry")
    full, deferred, detached_controls = set(), set(), set()
    for path, entries in matches.items():
        changes = None
        if any("functions" in entry for entry in entries):
            try:
                changes = quick_c_function_changes(root, base, path)
            except (subprocess.CalledProcessError, OSError, UnicodeDecodeError):
                changes = None
            if changes is not None:
                print(f"quick: {path}: changed functions: {', '.join(sorted(changes[0])) or 'none'}"
                      f"{'; code outside a function changed' if changes[1] else ''}", flush=True)
        for entry in entries:
            if "full" in entry:
                full.add((path, entry["full"]))
                detached_controls.update(entry.get("controls", ()))
                continue
            if narrowed_out(entry, changes):
                deferred.update(entry.get("controls", ()))
                continue
            targets.update(entry.get("targets", ()))
            names.update(entry.get("controls", ()))
            steps.update(entry.get("checks", ()))
            for selector in entry.get("cases", ()):
                suite, cases = registry_case(selector, suites)
                selected[suite].update(cases)
                if entry.get("smoke"):
                    smoke[suite].update(cases)
    if "tools/gate.py" in paths:
        changed, needs_full = gate_control_changes(root, base)
        names.update(changed - detached_controls)
        steps.add("registry")
        if needs_full:
            full.add(("tools/gate.py", "gate logic or a shared control definition changed"))
    if full:
        print("FULL REQUIRED: run the full gate before landing", flush=True)
        for path, reason in sorted(full):
            print(f"  {path!r}: {reason}", flush=True)
    deferred.update(detached_controls)
    if deferred - names:
        print(f"quick: controls left to the full gate: {', '.join(sorted(deferred - names))}",
              flush=True)
    if selected["reader"]:
        steps.update(("reader-cases", "cli-cases"))
    if selected["validator"]:
        steps.add("validator-cases")
    # Stages that build Lean targets share one .lake. Build them one at a
    # time before the parallel stages instead of racing on the same outputs.
    builds = sorted(steps & {"s25", "s25-agreement"})
    actions = [(name, checks[name]) for name in sorted(steps - set(builds))]
    if any(smoke.values()):
        actions.append(("smoke", lambda current: installed_smoke(current, smoke)))
    if names:
        ordered = [name for name in control_cases() if name in names]
        require(set(ordered) == names, f"registry: unknown controls: {', '.join(sorted(names - set(ordered)))}")
        actions.append(("controls", lambda current: controls(current, ordered)))
    if targets or actions or builds:
        limited_cpus()
        (root / ".lake").mkdir(exist_ok=True)
    if targets:
        with stage("build"):
            command(("lake", "build", *sorted(targets)), root)

    failed = False
    for name in builds:
        try:
            run_stage(root, name, checks[name])
        except (GateError, subprocess.CalledProcessError, OSError, ValueError, KeyError) as error:
            report_error(error)
            failed = True
    if actions:
        with ThreadPoolExecutor(max_workers=min(6, len(actions))) as pool:
            pending = [pool.submit(run_stage, root, name, action) for name, action in actions]
            for result in pending:
                try:
                    result.result()
                except (GateError, subprocess.CalledProcessError, OSError, ValueError, KeyError) as error:
                    report_error(error)
                    failed = True
    elif not targets and not builds:
        print("quick: no checks selected", flush=True)
    return 1 if failed else 3 if unmapped or full else 0


def quick_total(started, code):
    status = {0: "PASS", 1: "FAIL", 3: "FULL REQUIRED"}[code]
    print(f"quick: {status} in {time.monotonic() - started:.3f}s (exit {code})", flush=True)
    return code


def report_error(error):
    if isinstance(error, subprocess.CalledProcessError) and error.stdout:
        output = error.stdout
        print(os.fsdecode(output) if isinstance(output, bytes) else output, file=sys.stderr, end="")
    print(error, file=sys.stderr, flush=True)


def memory_peak():
    try:
        for line in Path("/proc/self/cgroup").read_text().splitlines():
            if line.startswith("0::"):
                group = line[3:].lstrip("/")
                return int((Path("/sys/fs/cgroup") / group / "memory.peak").read_text())
    except (OSError, ValueError):
        pass
    return None


def setup_frozen(options, source, result):
    work = Path(gettempdir()) if options.work is None else options.work.absolute()
    result["commit"] = git(source, "rev-parse", "--verify", "--end-of-options",
                           f"{options.frozen}^{{commit}}").decode().strip()
    commit = result["commit"]
    result["tree"] = git(source, "rev-parse", f"{commit}^{{tree}}").decode().strip()
    if options.work is None:
        work = Path(mkdtemp(prefix="frozen-gate-")).resolve()
    else:
        work = options.work.absolute()
        require(not work.exists() and not work.is_symlink(), f"frozen gate work directory already exists: {work}")
    command(("git", "clone", "--no-local", "--no-checkout", "--", source, work), source)
    if subprocess.run(("git", "cat-file", "-e", f"{commit}^{{commit}}"), cwd=work,
                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
        command(("git", "fetch", "--no-tags", "origin", commit), work)
    command(("git", "checkout", "--detach", commit), work)
    require(git(work, "rev-parse", "HEAD").decode().strip() == commit, "frozen gate checkout commit differs")
    require(git(work, "rev-parse", "HEAD^{tree}").decode().strip() == result["tree"],
            "frozen gate checkout tree differs")
    require(not git(work, "status", "--porcelain", "--untracked-files=all"), "frozen gate clone is dirty")
    require(file_mode(work / ".lake") is None, "frozen gate clone already has .lake")
    return work


def stream_frozen_gate(work, result, stages):
    scratch = work / ".git/gate-tmp"
    scratch.mkdir()
    commit = result["commit"]
    flake = f"git+{work.as_uri()}?rev={commit}"
    args = ("nix", "develop", "--no-update-lock-file", flake, "--command", "bash", "tools/gate.sh")
    print(f"+ {' '.join(args)}", flush=True)
    with subprocess.Popen(args, cwd=work, env=os.environ | {"TMPDIR": str(scratch)},
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                          errors="replace", bufsize=1) as gate:
        begun = {}
        for line in gate.stdout:
            print(line, end="", flush=True)
            line = line.rstrip("\r\n")
            name = line.partition(":")[0]
            if name in stages and name != "setup":
                if line == f"{name}: start":
                    begun.setdefault(name, time.monotonic())
                if match := re.fullmatch(r"[^:]+: (PASS|FAIL) in (\d+(?:\.\d+)?)s", line):
                    status, seconds = match.groups()
                    stages[name].update(status=status.lower(), seconds=float(seconds))
            if re.fullmatch(r"controls: \d+ total planted failures caught", line):
                result["planted_controls"] = line
        result["gate_exit"] = gate.wait()
        if result["gate_exit"] < 0:
            result["gate_exit"] = 128 - result["gate_exit"]
        if result["gate_exit"]:
            for name, start in begun.items():
                if stages[name]["status"] == "not-run":
                    stages[name].update(status="fail", seconds=round(time.monotonic() - start, 3))


def frozen_gate(options):
    started = time.monotonic()
    source = options.source.resolve()
    stages = {name: {"name": name, "status": "not-run", "seconds": None}
              for name in ("setup", "lockfiles", "build", *dict(CHECKS), *dict(NODE_CHECKS),
                           "controls")}
    result = {
        "schema_version": 1, "commit": options.frozen, "tree": None, "source": str(source),
        "start_utc": datetime.now(timezone.utc).isoformat(), "end_utc": None, "wall_seconds": None,
        "stages": list(stages.values()), "planted_controls": None, "gate_exit": None,
        "overall": "fail", "peak_memory_bytes": None,
    }
    temporary = None
    try:
        with stage("setup"):
            work = setup_frozen(options, source, result)
        stages["setup"].update(status="pass", seconds=round(time.monotonic() - started, 3))
        stream_frozen_gate(work, result, stages)
        if result["gate_exit"] == 0:
            result["overall"] = "pass"
    except (GateError, subprocess.CalledProcessError, OSError, ValueError) as error:
        if stages["setup"]["status"] == "not-run":
            stages["setup"].update(status="fail", seconds=round(time.monotonic() - started, 3))
        report_error(error)
    finally:
        result.update(end_utc=datetime.now(timezone.utc).isoformat(),
                      wall_seconds=round(time.monotonic() - started, 3), peak_memory_bytes=memory_peak())
        try:
            options.result.parent.mkdir(parents=True, exist_ok=True)
            with NamedTemporaryFile(mode="w", encoding="utf-8", dir=options.result.parent,
                                    prefix=f".{options.result.name}-", delete=False) as report:
                temporary = Path(report.name)
                json.dump(result, report, indent=2)
                report.write("\n")
            temporary.replace(options.result)
        finally:
            if temporary is not None:
                temporary.unlink(missing_ok=True)
    print(f"frozen gate: {result['overall']} in {result['wall_seconds']:.3f}s ({options.result})",
          flush=True)
    return 0 if result["overall"] == "pass" else 1


def main():
    mode = sys.argv[1:2]
    if mode == ["--quick-worker"] and len(sys.argv) == 3:
        return quick_worker(ROOT, sys.argv[2])
    if mode == ["quick"]:
        parser = argparse.ArgumentParser(prog="gate.py quick")
        parser.add_argument("--base", required=True)
        options = parser.parse_args(sys.argv[2:])
        return quick(ROOT, options.base, parser)
    if mode == ["full"]:
        parser = argparse.ArgumentParser(prog="gate.py full")
        parser.add_argument("--frozen", required=True)
        parser.add_argument("--source", type=Path, default=ROOT)
        parser.add_argument("--work", type=Path)
        parser.add_argument("--result", type=Path, required=True)
        options = parser.parse_args(sys.argv[2:])
        return frozen_gate(options)
    if sys.argv[1:] == ["--registry"]:
        with stage("registry"):
            registry_check(ROOT)
        return
    if mode == ["--node-stage"] and len(sys.argv) == 3:
        name = sys.argv[2]
        actions = dict(NODE_CHECKS) | {"node-controls": node_control_stage}
        require(name in actions, f"unknown node stage: {name}")
        limited_cpus()
        run_stage(ROOT, name, actions[name])
        return
    if mode == ["--verifier-smoke"] and len(sys.argv) == 4:
        verifier_smoke(Path(sys.argv[2]), {suite: set(names) for suite, names in json.loads(sys.argv[3]).items()})
        return
    if sys.argv[1:] == ["--validator-record"]:
        validator_record(ROOT)
        return
    if sys.argv[1:2] == ["--control"] and len(sys.argv) == 3:
        name = sys.argv[2]
        with stage(name), scratch_copy(ROOT, name) as scratch:
            copied = {path: file_mode(scratch / path) is not None for path in tracked_paths(ROOT)}
            control_cases()[name](scratch)
            check_plant_mapping(ROOT, scratch, name, copied)
        return
    require(len(sys.argv) == 1, "unexpected gate arguments")
    root = ROOT
    limited_cpus()
    (root / ".lake").mkdir(exist_ok=True)
    with stage("lockfiles"):
        lockfiles(root)
    with stage("build"):
        command(("lake", "build", *BUILD_TARGETS), root)
    run_parallel_checks(root, CHECKS)
    # Keep the node's independent imports and kernel replay outside the parallel replay lanes.
    for name, action in NODE_CHECKS:
        run_stage(root, name, action)
    names = list(control_cases())
    with stage("controls"):
        controls(root, names)
    print(f"controls: {len(names)} total planted failures caught", flush=True)


if __name__ == "__main__":
    started = time.monotonic()
    try:
        code = main()
    except (GateError, subprocess.CalledProcessError, OSError, ValueError, KeyError) as error:
        if isinstance(error, subprocess.CalledProcessError) and error.stdout:
            print(error.stdout, file=sys.stderr, end="")
        print(f"gate: FAIL in {time.monotonic() - started:.3f}s: {error}", file=sys.stderr)
        sys.exit(1)
    if code is not None:
        sys.exit(code)
    print(f"gate: PASS in {time.monotonic() - started:.3f}s")
