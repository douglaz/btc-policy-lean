"""Inspect the regular and dynamic ELF symbol tables of the shipped executables."""

import argparse
from pathlib import Path
import re
import subprocess


# These entry points are reserved for the native node and operator shim.
HOOK_SYMBOL = "btc_policy_operator_kill_hook"
NATIVE_SYMBOLS = {
    HOOK_SYMBOL,
    "btc_policy_operator_isolate_hook",
    "btc_policy_operator_sync_path",
    "btc_policy_operator_seal_publish",
    "btc_policy_operator_create_ceremony_dir",
    "btc_policy_node_key_load",
    "btc_policy_node_key_generate",
    "btc_policy_node_key_public",
    "btc_policy_node_key_sign",
    "btc_policy_node_sign_share",
    "btc_policy_node_verify_share",
    "btc_policy_node_verify_signature",
    "btc_policy_node_verify_compact",
    "btc_policy_node_link_address",
    "btc_policy_node_key_channel",
    "btc_policy_node_key_destroy",
    "btc_policy_node_wipe_bytes",
    "btc_policy_node_random_bytes",
    "btc_policy_node_slots_create",
    "btc_policy_node_slots_put",
    "btc_policy_node_slots_salt",
    "btc_policy_node_slots_read",
    "btc_policy_node_slots_holds",
    "btc_policy_node_slots_wipe",
    "btc_policy_node_harden_process",
    "btc_policy_node_watch_interrupt",
    "btc_policy_node_interrupted",
    "btc_policy_node_read_setup_input",
    "btc_policy_node_pairing_output",
    "btc_policy_node_link_deadline_passed",
    "btc_policy_node_path_absent",
    "btc_policy_node_directory_namespace",
    "btc_policy_node_read_locked_line",
    "btc_policy_node_lock_bytes",
    "btc_policy_node_locked_allocate",
    "btc_policy_node_locked_view",
    "btc_policy_node_locked_keep",
    "btc_policy_node_locked_put",
    "btc_policy_node_locked_copy_from",
    "btc_policy_node_locked_copy",
    "btc_policy_node_locked_equal",
    "btc_policy_node_read_secret_line",
    "btc_policy_node_read_pin_lines",
    "btc_policy_node_confirm_line",
    "btc_policy_node_locked_wipe",
    "btc_policy_node_tls_with_proof",
    "btc_policy_node_link_presented",
    "btc_policy_node_listener_pending",
    "btc_policy_node_link_arm_from_arrival",
    "btc_policy_node_abort_on_panic",
    "btc_policy_node_guard_create",
    "btc_policy_node_guard_read",
    "btc_policy_node_guard_close",
    "btc_policy_node_guard_heartbeat",
    "btc_policy_node_guard_compare",
    "btc_policy_node_guard_wallet",
    "btc_policy_node_guard_sever",
    "btc_policy_node_link_open",
    "btc_policy_node_link_begin",
    "btc_policy_node_link_finish",
    "btc_policy_node_link_fill_locked",
    "btc_policy_node_link_recv",
    "btc_policy_node_link_close",
    "btc_policy_node_link_dial",
    "btc_policy_node_link_local",
    "btc_policy_node_resolve",
    "btc_policy_node_link_arm",
    "btc_policy_node_link_admit",
    "btc_policy_node_link_reply",
    "btc_policy_node_tls_create",
    "btc_policy_node_tls_classify",
    "btc_policy_node_tls_unbound",
    "btc_policy_node_tls_public", "btc_policy_node_link_answer", "btc_policy_node_create_private",
    "btc_policy_node_write_private", "btc_policy_node_read_secret_file",
    "btc_policy_node_tls_listen",
    "btc_policy_node_tls_accept",
}
WIPE_SYMBOL = "btc_policy_node_wipe_bytes"
TEST_SYMBOL = re.compile(r"(?:^|_)(?:Tests|Node_TestHook|node_test)(?:_|$)")
TABLE = re.compile(r"Symbol table '(\.dynsym|\.symtab)'")


def inspect_binary(executable, *, installed_node=False, node_test=False, operator=False, evidence=None):
    tables = set()
    forbidden = set()
    count = 0
    defined = set()
    with subprocess.Popen(("readelf", "-Ws", executable), text=True, stdout=subprocess.PIPE) as reader:
        for line in reader.stdout:
            match = TABLE.match(line)
            if match:
                tables.add(match[1])
                if evidence is not None:
                    evidence.write(line)
                continue
            row = line.split()
            if len(row) < 8 or not row[0].removesuffix(":").isdecimal():
                continue
            count += 1
            symbol = row[7].partition("@")[0]
            if symbol in NATIVE_SYMBOLS and (installed_node or node_test or operator):
                if row[6] != "UND":
                    defined.add(symbol)
            elif symbol in NATIVE_SYMBOLS:
                forbidden.add(f"{executable.name}: reserved native symbol {symbol}")
            if (installed_node or operator) and TEST_SYMBOL.search(symbol):
                forbidden.add(f"{executable.name}: test symbol {symbol}")
        if reader.wait():
            raise ValueError(f"{executable.name}: readelf failed")
    if tables != {".dynsym", ".symtab"}:
        raise ValueError(f"{executable.name}: expected both ELF symbol tables")
    required = NATIVE_SYMBOLS if installed_node else {WIPE_SYMBOL}
    if operator:
        required = required | {HOOK_SYMBOL}
    if (installed_node or node_test or operator) and not required <= defined:
        raise ValueError(f"{executable.name}: missing native definitions {sorted(required - defined)}")
    if forbidden:
        raise ValueError("\n".join(sorted(forbidden)))
    if evidence is not None:
        print(f"{executable.name}: checked {count} named symbol entries", file=evidence)


def inspect(installed, test=None, evidence=None):
    # The operator kit links the parts of the node's native shim it calls. The verifier links none of it.
    for name in ("btc-policy-node", "btc-policy-operator", "btc-policy-verify"):
        if evidence is not None:
            print(f"readelf -Ws {name}", file=evidence)
        inspect_binary(installed / name, installed_node=name == "btc-policy-node",
                       operator=name == "btc-policy-operator", evidence=evidence)
    if test is not None:
        if evidence is not None:
            print(f"readelf -Ws {test.name}", file=evidence)
        inspect_binary(test, node_test=True, evidence=evidence)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--test", type=Path)
    args = parser.parse_args()
    try:
        inspect(args.directory, test=args.test)
    except (OSError, ValueError) as error:
        parser.exit(1, f"ELF symbols: {error}\n")
    print("ELF symbols: PASS")
