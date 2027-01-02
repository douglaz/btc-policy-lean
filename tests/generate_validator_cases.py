"""Generate transaction requests and independent expected results."""

import argparse
import base64
from dataclasses import dataclass, replace
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy


ROOT = Path(__file__).resolve().parents[1]
B64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
BECH = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
MAGIC = b"psbt\xff"
MEMBER = "stage-2:refresh:"
MAX_U64 = (1 << 64) - 1
VAULTS = ("good-bitcoin", "good-signet", "good-regtest", "good-lock-alternatives")
SEED = "refresh-one-input"
CLASS = "PSBT_INCONSISTENT:transaction_class"
DEST = "DEST_NOT_ALLOWED:destination_allowlist"
CHANGE = "CHANGE_NOT_DERIVABLE:verified_change"

INCONSISTENT = "The transaction is inconsistent with the validation rules."
GENERAL_EXPLANATIONS = {
    "vault:": "The public ceremony artifacts could not be verified.",
    "request:": "The signing request could not be read or matched to the sealed vault.",
    "output-write": "Could not write or flush standard output.",
}
STAGE_TWO = {
    "refresh": "The refresh transaction failed validation against the sealed vault.",
    "spend": "The spend transaction failed validation against the sealed vault.",
    "escape": "The Escape transaction failed validation against the sealed vault.",
}
SINGLE_CODE_EXPLANATIONS = {
    "stage-3:refresh:" + CLASS: INCONSISTENT,
    "stage-3:group:self-pair": "The spend and Escape must be different unsigned transactions.",
    "stage-3:group:escape-pair": "The spend and Escape cannot both pay only the escape destination.",
    "stage-3:spend:" + CLASS: INCONSISTENT + " The spend must be hot-class.",
    "stage-3:escape:PSBT_INCONSISTENT:escape:transaction_class": INCONSISTENT + " The Escape must be escape-class.",
    "stage-3:group:input-set": "The spend and Escape must spend the same non-empty set of outpoints.",
    "stage-3:escape:sequence": "Every Escape input must have nSequence 0xfffffffd.",
    "stage-5:spend:locktime": "The spend must have zero nLockTime.",
    "stage-5:spend:version": "The spend must use transaction version 2.",
    "stage-5:escape:locktime": "The Escape must have zero nLockTime.",
    "stage-5:escape:version": "The Escape must use transaction version 2.",
}


def refusal_explanation(code):
    """Use the refusal wording recorded in the trust boundary."""
    for prefix in ("vault:", "request:"):
        if code.startswith(prefix):
            return GENERAL_EXPLANATIONS[prefix]
    stage, member, reason = code.split(":", 2)
    if stage == "stage-2":
        return INCONSISTENT if reason.startswith("PSBT_INCONSISTENT:") else STAGE_TWO[member]
    return SINGLE_CODE_EXPLANATIONS[f"{stage}:{member}:{reason}"]


def le(n, size=4):
    return n.to_bytes(size, "little")


def compact(n):
    for marker, size in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * size):
            return bytes([n]) if n < 253 else bytes([marker]) + le(n, size)
    raise ValueError(n)


def framed(data):
    return compact(len(data)) + data


def double_sha(data):
    return sha256(sha256(data).digest()).digest()


def b64(data):
    return base64.b64encode(data).decode("ascii")


def p2wsh(script):
    return b"\0\x20" + sha256(script).digest()


def witness_script(template):
    def push_key(key):
        return b"\x21" + bytes.fromhex(key)

    nodes = template["node_keys"]
    lock = le(template["recovery_timelock"], 3)
    return b"".join([b"\x63", push_key(template["user_key"]), b"\xad",
                     bytes([0x50 + template["threshold"]]), *map(push_key, nodes),
                     bytes([0x50 + len(nodes)]), b"\xae\x67\x03", lock, b"\xb2\x69\x52",
                     *map(push_key, template["recovery_keys"]), b"\x53\xae\x68"])


def segwit_address(hrp, version, program):
    bits = "".join(f"{b:08b}" for b in program)
    bits += "0" * (-len(bits) % 5)
    words = [version, *(int(bits[i:i + 5], 2) for i in range(0, len(bits), 5))]
    expanded = [ord(c) >> 5 for c in hrp] + [0] + [ord(c) & 31 for c in hrp]
    checksum = 1
    for word in expanded + words + [0] * 6:
        top, checksum = checksum >> 25, ((checksum & 0x1ffffff) << 5) ^ word
        for bit, polynomial in enumerate((0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3)):
            if top & (1 << bit):
                checksum ^= polynomial
    checksum ^= 1 if version == 0 else 0x2bc830a3
    return hrp + "1" + "".join(BECH[word] for word in words + [
        (checksum >> shift) & 31 for shift in range(25, -1, -5)
    ])


def payee(network, script, base58check):
    if script[:2] in (b"\0\x14", b"\0\x20") and len(script) == 2 + script[1]:
        hrp = {"bitcoin": "bc", "signet": "tb", "regtest": "bcrt"}[network]
        return segwit_address(hrp, 0, script[2:])
    if script.startswith(b"\x76\xa9\x14") and script.endswith(b"\x88\xac") and len(script) == 25:
        return base58check(bytes([0 if network == "bitcoin" else 111]) + script[3:23])
    if script.startswith(b"\xa9\x14") and script.endswith(b"\x87") and len(script) == 23:
        return base58check(bytes([5 if network == "bitcoin" else 196]) + script[2:22])
    return script.hex()


def display_member(report, tx, amounts, ws, label, base58check):
    vault_script = p2wsh(ws)
    outflow = sum(o.amount for o in tx.outputs if o.script != vault_script)
    fee = sum(amounts) - sum(o.amount for o in tx.outputs)
    lines = [f"{label}: {fee} sat fee, {outflow} sat leaving the vault, {len(tx.inputs)} input(s)"]
    for i, output in enumerate(tx.outputs):
        address = payee(report["network"], output.script, base58check)
        suffix = " (vault change)" if output.script == vault_script else ""
        lines.append(f"  output {i}: {output.amount} sat to {address}{suffix}")
    return "\n".join(lines) + "\n"


def display_header(report):
    return f"vault {report['wallet_id']} authorization (caller hint; the sealed state is authority)\n"


@dataclass(frozen=True)
class Input:
    txid: bytes
    vout: int = 0
    sequence: int = 0xfffffffd
    script: bytes = b""

    def outpoint(self):
        return self.txid + le(self.vout)

    def encode(self):
        return self.outpoint() + framed(self.script) + le(self.sequence)


@dataclass(frozen=True)
class Output:
    amount: int
    script: bytes

    def encode(self):
        return le(self.amount, 8) + framed(self.script)


@dataclass(frozen=True)
class Tx:
    inputs: tuple
    outputs: tuple
    version: int = 2
    locktime: int = 0

    def encode(self, witnesses=(), flag=1):
        body = (compact(len(self.inputs)) + b"".join(i.encode() for i in self.inputs)
                + compact(len(self.outputs)) + b"".join(o.encode() for o in self.outputs))
        marker = bytes([0, flag]) if witnesses else b""
        witness = b"".join(compact(len(w)) + b"".join(map(framed, w)) for w in witnesses)
        return le(self.version) + marker + body + witness + le(self.locktime)

    def digest(self, i, script, amount):
        return double_sha(b"".join([
            le(self.version),
            double_sha(b"".join(txin.outpoint() for txin in self.inputs)),
            double_sha(b"".join(le(txin.sequence) for txin in self.inputs)),
            self.inputs[i].outpoint(), framed(script), le(amount, 8), le(self.inputs[i].sequence),
            double_sha(b"".join(txout.encode() for txout in self.outputs)),
            le(self.locktime), le(1),
        ])).hex()


def serialize_map(fields):
    return b"".join(framed(key) + framed(value) for key, value in fields) + b"\0"


def psbt(tx, inputs, outputs, extra_globals=()):
    return (MAGIC + serialize_map([(b"\0", tx), *extra_globals])
            + b"".join(serialize_map(m) for m in [*inputs, *outputs]))


def parent(tx, vout, script):
    """`CHN-22`: the input map carries its full parent and the witness_utxo that parent gives."""
    txin = Input(double_sha(tx.encode()), vout)
    fields = [(b"\0", tx.encode()), (b"\x01", tx.outputs[vout].encode()), (b"\x03", le(1))]
    if script is not None:
        fields.append((b"\x05", script))
    return txin, fields


def change(fields, key, value=None):
    return [(k, v if k != key else value) for k, v in fields if k != key or value is not None]


def vector_cases(record, bips):
    document = (bips / "bip-0174.mediawiki").read_text()
    invalid = document.split("The following are invalid PSBTs:", 1)[1].split("The following are valid PSBTs:", 1)[0]
    vectors = re.findall(r"^\* Case: (.+)\n\*\* Bytes in Hex: <pre>([0-9a-f]+)</pre>", invalid, re.M)
    reasons = (
        "psbt-magic", "map-counts", "key-type", "missing-transaction", "duplicate-key",
        "key-data", "key-data", "key-type", "key-type", "key-type", "key-type", "key-data",
        # Final and redeem fields are outside the profile, and excess maps precede key checks.
        "key-type", "key-type", "key-type", "map-counts", "key-type", "key-type",
        "transaction-framing", "transaction-framing",
    )
    for i, ((caption, payload), reason) in enumerate(zip(vectors, reasons, strict=True), 1):
        record(f"bip174-invalid-{i:02}", payload=bytes.fromhex(payload), reason=MEMBER + reason, source=caption)

    document = (bips / "bip-0143.mediawiki").read_text()
    example = document.split("=== P2SH-P2WSH ===", 1)[1].split("hash preimage for NONE:", 1)[0]
    tx = re.search(r"unsigned transaction: ([0-9a-f]+)", example)[1]
    script = re.search(r"witnessScript: ([0-9a-f]+)", example)[1]
    amount = int.from_bytes(bytes.fromhex(re.search(r"amount:\s+([0-9a-f]+)", example)[1]), "little")
    digest = re.search(r"sigHash:\s+([0-9a-f]+)", example)[1]
    return {"transaction": tx, "script": script, "amount": amount, "digest": digest}



def destination_cases(pair, script_at, fixtures, coins, derivation):
    """Hot destination forms and the Escape member's destination scan (`CHN-19`)."""
    one, two = coins
    escape = script_at(fixtures["RANGED"])
    hot = script_at(fixtures["HOT"])
    vault_script = pair.vault_script
    for name, (_, descriptor, branch, index) in fixtures["FORMS"].items():
        vault = "destination-" + name
        target = hot if name == "wpkh" else script_at(descriptor, branch, index)
        coverage = ["descriptor-" + name]
        if branch:
            coverage.append("later-branch")
        if index == pair.report(vault)["max_derivation_index"] and index:
            coverage.append("inclusive-bound")
        if name == "wpkh":
            coverage.append("index-zero")
        # The Escape pays index 1 where the bound allows, so index 0 is free for the scan controls.
        bound = pair.report(vault)["max_derivation_index"]
        paid = script_at(fixtures["RANGED"], index=min(1, bound))
        pair.good("hot-" + name, pair.tx(one, (100_000, target), (65_000, vault_script)),
                  pair.tx(one, (165_000, paid)), one, one, *coverage, vault=vault)

    vault = "destination-wpkh"
    ranged = fixtures["RANGED"]
    bound = pair.report(vault)["max_derivation_index"]
    boundary = script_at(ranged, index=bound)
    stranger = b"\x51"
    hint = [(b"\x02" + derivation, b"\0" * 4)]
    several = pair.tx(two, (100_000, hot), (130_000, vault_script))
    pair.good("escape-several-outputs", several,
              pair.tx(two, (100_000, escape), (81_000, boundary), (50_000, escape)), two, two,
              "inclusive-bound", "several-inputs", "several-outputs", vault=vault)

    def bad(name, scripts, reason, *, maps=None, coverage=()):
        broken = pair.tx(one, *scripts)
        pair.pair("escape-" + name, escape=pair.encode(broken, one, maps=maps), vault=vault,
                  reason="stage-2:escape:" + reason, coverage=list(coverage))

    bad("beyond-bound", [(165_000, script_at(ranged, index=bound + 1))], "DEST_NOT_ALLOWED:escape:destination_allowlist",
        coverage=["beyond-bound"])
    bad("hint-only-change", [(150_000, escape), (15_000, stranger)], "CHANGE_NOT_DERIVABLE:escape:verified_change",
        maps=[[], hint])
    for label, maps, reason in (("plain", [[], hint], "DEST_NOT_ALLOWED:escape:destination_allowlist"),
                                ("hint", [hint, []], "CHANGE_NOT_DERIVABLE:escape:verified_change")):
        bad("first-" + label, [(100_000, stranger), (65_000, b"\x52")], reason, maps=maps)


def refresh_destination_cases(refresh, script_at, fixtures, derivation):
    hint = [(b"\x02" + derivation, b"\0" * 4)]
    for role, script in (("escape", script_at(fixtures["RANGED"])), ("hot", script_at(fixtures["HOT"]))):
        refresh("refresh-" + role + "-class", [(165_000, script)], "stage-3:refresh:" + CLASS,
                coverage=["refresh-destination-class"])
    refresh("refresh-stranger-hint", [(165_000, b"\x51")], MEMBER + CHANGE, maps=[hint],
            coverage=["refresh-stranger-hint"])


class Pairs:
    """Spend requests: one Hot spend and its single Escape over the same coins."""

    def __init__(self, record, vault_cases, ws, base58check, prefix="spend-"):
        self.record = record
        self.prefix = prefix
        self.vault_cases = vault_cases
        self.ws = ws
        self.vault_script = p2wsh(ws)
        self.base58check = base58check

    def report(self, vault):
        return self.vault_cases[vault]["report"]

    @staticmethod
    def tx(coins, *outputs, **fields):
        return Tx(tuple(coin[0] for coin in coins), tuple(Output(*output) for output in outputs), **fields)

    @staticmethod
    def encode(transaction, coins, *, maps=None, inputs=None, globals_=()):
        if inputs is None:
            inputs = [coin[1] for coin in coins]
        if maps is None:
            maps = [[] for _ in transaction.outputs]
        return b64(psbt(transaction.encode(), inputs, maps, globals_))

    def pair(self, name, spend=None, escape=None, *, vault="destination-wpkh", reason=None, **expected):
        data = {"spend": {"wallet_id": self.report(vault)["wallet_id"],
                          "spend": spend or self.primary_psbt, "escape": escape or self.base_psbt}}
        self.record(self.prefix + name, vault=vault, data=data, reason=reason, **expected)

    def good(self, name, spend, escape, primary_coins, escape_coins, *coverage, vault="destination-wpkh",
             ws=None):
        ws = ws or self.ws
        report = self.report(vault)
        display = display_header(report)
        digests = []
        for member, coins, label in ((spend, primary_coins, "primary hot-destination transaction"),
                                     (escape, escape_coins, "escape-destination transaction")):
            amounts = [coin[2] for coin in coins]
            display += display_member(report, member, amounts, ws, label, self.base58check)
            digests.extend(member.digest(i, ws, amount) for i, amount in enumerate(amounts))
        self.pair(name, self.encode(spend, primary_coins), self.encode(escape, escape_coins), vault=vault,
                  display=display, digests=digests, coverage=list(coverage))


def spend_cases(pair, script_at, fixtures, coins, sibling, foreign, derivation):
    vault = "destination-wpkh"
    budget = pair.report(vault)["hot_max_per_tx"]
    vault_script = pair.vault_script
    escape_script = script_at(fixtures["RANGED"])
    hot_script = script_at(fixtures["HOT"])
    hint = [(b"\x02" + derivation, b"\0" * 4)]
    tx, encode = pair.tx, pair.encode
    one, two = coins
    legacy = one[0]

    primary = tx(one, (100_000, hot_script), (65_000, vault_script))
    base = tx(one, (165_000, escape_script))
    pair.primary_psbt = encode(primary, one)
    pair.base_psbt = encode(base, one)

    pair.good("one-input", primary, base, one, one, "one-input", "spend-change", "escape-no-change")
    several = tx(two, (80_000, hot_script), (40_000, hot_script), (110_000, vault_script))
    several = replace(several, inputs=(replace(several.inputs[0], sequence=0), several.inputs[1]))
    sweep = tx(two, (225_000, escape_script))
    pair.good("two-inputs", several, sweep, two, two,
              "several-inputs", "several-hot-outputs", "non-composer-fields")
    pair.good("reordered-inputs", several, replace(sweep, inputs=sweep.inputs[::-1]), two, two[::-1],
              "reordered-inputs")
    floor = "destination-coverage-floor"
    pair.good("fee-cap-equality", tx(one, (153_000, hot_script)), tx(one, (153_000, escape_script)),
              one, one, "fee-cap-equality", vault=floor)
    at_floor = tx(one, (86_700, escape_script), (78_300, vault_script))
    pair.good("escape-coverage-floor", primary, at_floor, one, one, "escape-change", "coverage-floor",
              vault=floor)
    below = tx(one, (86_699, escape_script), (78_301, vault_script))
    pair.pair("escape-below-coverage", escape=encode(below, one), vault=floor,
              reason="stage-2:escape:PSBT_INCONSISTENT:escape:transaction_class", coverage=["coverage-floor"])

    funding = Tx((Input(bytes(range(32)), sequence=7),), (Output(2 * budget, vault_script),))
    large = ((*parent(funding, 0, pair.ws), 2 * budget),)
    # The two outputs and the 5,000 sat fee together charge the member exactly the budget.
    at_budget = (budget // 2, budget - 5_000 - budget // 2)
    large_primary = tx(large, (at_budget[0], hot_script), (at_budget[1], hot_script), (budget, vault_script))
    large_escape = tx(large, (2 * budget - 5_000, escape_script))
    pair.good("hot-budget-equality", large_primary, large_escape, large, large, "hot-budget-equality")

    for member, good_member, good_other in (("spend", primary, pair.base_psbt),
                                            ("escape", base, pair.primary_psbt)):
        def bad(name, reason, broken, check=None, *, other=None):
            other = good_other if other is None else other
            spend, escape = (broken, other) if member == "spend" else (other, broken)
            prefix = "escape:" if check and member == "escape" else ""
            suffix = f":{prefix}{check}" if check else ""
            pair.pair(f"{member}-{name}", spend, escape, reason=f"stage-2:{member}:{reason}{suffix}")

        stranger = tx(one, (165_000, b"\x51"))
        bad("stranger", "DEST_NOT_ALLOWED", encode(stranger, one), "destination_allowlist")
        bad("stranger-hint", "CHANGE_NOT_DERIVABLE", encode(stranger, one, maps=[hint]), "verified_change")
        allowed = good_member.outputs[0].script
        bad("fee-over", "FEE_EXCEEDS_CAP", encode(tx(one, (152_999, allowed)), one), "fee_cap")
        bad("overspend", "overspend", encode(tx(one, (170_001, allowed)), one))
        bad("missing-witness-utxo", "missing-witness-utxo",
            encode(good_member, one, inputs=[change(legacy[1], b"\x01")]))
        bad("missing-non-witness-utxo", "missing-non-witness-utxo",
            encode(good_member, one, inputs=[change(legacy[1], b"\0")]))
        bad("non-witness-utxo", "non-witness-utxo",
            encode(good_member, one, inputs=[change(legacy[1], b"\0", replace(legacy[3], locktime=1).encode())]))
        bad("map-count", "map-counts", encode(good_member, one, maps=[[]] * (len(good_member.outputs) - 1)))
        bad("base64", "base64", "!!!!")
        bad("container", "psbt-magic", b64(b"tx"))
        bad("transaction", "transaction-framing", b64(psbt(b"\0", [legacy[1]], [[]])))
        bad("empty-outputs", "PSBT_INCONSISTENT", encode(tx(one), one), "psbt_consistency")
        foreign_coin = (foreign,)
        bad("foreign-input", "UNKNOWN_INPUT", encode(tx(foreign_coin, (165_000, allowed)), foreign_coin),
            "input_ownership")
        bad("mixed", "PSBT_INCONSISTENT", encode(tx(one, (120_000, hot_script), (45_000, escape_script)), one),
            "transaction_class")
        # CHN-19: both destinations are P2WPKH, whose Core dust threshold is 294 sat.
        bad("dust-output", "PSBT_INCONSISTENT", encode(tx(one, (293, allowed), (164_707, vault_script)), one),
            "psbt_consistency")
        bad("zero-output", "PSBT_INCONSISTENT", encode(tx(one, (165_000, allowed), (0, vault_script)), one),
            "psbt_consistency")
        fanout = tx(one, (145_000, allowed), (10_000, vault_script), (10_000, vault_script))
        bad("vault-output-count", "PSBT_INCONSISTENT", encode(fanout, one), "transaction_class")

        other = encode(large_escape if member == "spend" else large_primary, large)
        hot_over = at_budget[1] + 1
        if member == "spend":
            mixed = tx(large, (budget, hot_script), (budget - 5_000, escape_script))
            bad("mixed-over-budget", "PSBT_INCONSISTENT", encode(mixed, large), "transaction_class", other=other)
        over = tx(large, (at_budget[0], hot_script), (hot_over, hot_script),
                  (budget - 1, vault_script))
        bad("budget-over", "HOT_BUDGET_EXCEEDED", encode(over, large), "hot_budget", other=other)
        destination_and_budget = replace(over, outputs=(*over.outputs[:2], Output(1, b"\x51"),
                                                         Output(budget - 2, vault_script)))
        bad("destination-before-budget", "DEST_NOT_ALLOWED", encode(destination_and_budget, large),
            "destination_allowlist", other=other)
        # SPN-26: policy evaluation (POL-6) comes before the dust threshold of the shape check.
        # A 293 sat P2WPKH output is dust, and the member is over the Hot budget by one sat.
        budget_and_dust = tx(large, (budget - 4_000, hot_script), (293, hot_script), (budget - 1, vault_script))
        bad("budget-before-dust", "HOT_BUDGET_EXCEEDED", encode(budget_and_dust, large), "hot_budget", other=other)
        fee_and_dust = tx(one, (293, allowed), (152_000, allowed))
        bad("fee-before-dust", "FEE_EXCEEDS_CAP", encode(fee_and_dust, one), "fee_cap")
        budget_and_fee = replace(over, outputs=over.outputs[:2])
        bad("fee-before-budget", "FEE_EXCEEDS_CAP", encode(budget_and_fee, large), "fee_cap", other=other)

    # CHN-19: each destination script type on both sides of its own Core dust threshold.
    for name, vault_name, threshold in (("p2wpkh", "destination-wpkh", 294), ("p2wsh", "destination-wsh-pk", 330),
                                        ("p2sh", "destination-sh-wsh", 540), ("p2pkh", "destination-bare-pkh", 546)):
        _, descriptor, branch, index = fixtures["FORMS"][vault_name.removeprefix("destination-")]
        target = hot_script if name == "p2wpkh" else script_at(descriptor, branch, index)
        paid = script_at(fixtures["RANGED"], index=min(1, pair.report(vault_name)["max_derivation_index"]))
        sweep_one = tx(one, (165_000, paid))
        pair.good(f"dust-{name}-at-threshold", tx(one, (threshold, target), (165_000 - threshold, vault_script)),
                  sweep_one, one, one, "dust-threshold-equality", vault=vault_name)
        pair.pair(f"dust-{name}-below-threshold",
                  encode(tx(one, (threshold - 1, target), (165_001 - threshold, vault_script)), one),
                  encode(sweep_one, one), vault=vault_name, reason="stage-2:spend:PSBT_INCONSISTENT:psbt_consistency")
    pair.good("dust-vault-change-at-threshold", tx(one, (164_670, hot_script), (330, vault_script)), base,
              one, one, "dust-threshold-equality")
    pair.pair("dust-vault-change-below-threshold", encode(tx(one, (164_671, hot_script), (329, vault_script)), one),
              reason="stage-2:spend:PSBT_INCONSISTENT:psbt_consistency")

    pair.pair("spend-before-escape", encode(tx(one, (165_000, b"\x51")), one), "!!!!",
              reason="stage-2:spend:" + DEST)

    def shape(name, rule, spend=primary, escape=base, primary_coins=one, escape_coins=one, *, globals_=()):
        pair.pair(name, encode(spend, primary_coins), encode(escape, escape_coins, globals_=globals_),
                  reason=rule)

    shape("self-pair", "stage-3:group:self-pair", escape=primary, globals_=[(b"\xfb", le(0))])
    shape("self-pair-before-escape-pair", "stage-3:group:self-pair", spend=base)
    shape("escape-pair", "stage-3:group:escape-pair", spend=replace(base, locktime=42))
    refresh = tx(one, (165_000, vault_script))
    shape("primary-refresh-class", "stage-3:spend:" + CLASS, spend=refresh)
    shape("primary-escape-class", "stage-3:spend:" + CLASS, spend=base, escape=primary)
    shape("primary-version", "stage-5:spend:version", spend=replace(primary, version=1))
    shape("primary-locktime", "stage-5:spend:locktime", spend=replace(primary, locktime=42))
    escape_class = "stage-3:escape:PSBT_INCONSISTENT:escape:transaction_class"
    shape("escape-hot-class", escape_class, escape=replace(primary, version=3))
    shape("escape-refresh-class", escape_class, escape=refresh)
    shape("class-before-sequence", escape_class,
          escape=replace(refresh, inputs=(replace(refresh.inputs[0], sequence=0xfffffffc),)))
    different_vout = (sibling,)
    shape("disjoint-inputs", "stage-3:group:input-set", escape=tx(different_vout, (85_000, escape_script)),
          escape_coins=different_vout)
    overlap_primary = (legacy, sibling)
    shape("overlapping-inputs", "stage-3:group:input-set",
          spend=tx(overlap_primary, (100_000, hot_script), (155_000, vault_script)),
          escape=sweep, primary_coins=overlap_primary, escape_coins=two)
    for i in range(len(two)):
        off = replace(sweep, inputs=tuple(replace(coin, sequence=0xfffffffc) if j == i else coin
                                         for j, coin in enumerate(sweep.inputs)))
        shape(f"escape-sequence-{i}", "stage-3:escape:sequence", several, off, two, two)
    shape("sequence-before-locktime", "stage-3:escape:sequence",
          escape=replace(base, locktime=1, inputs=(replace(base.inputs[0], sequence=0xfffffffc),)))
    shape("escape-locktime", "stage-5:escape:locktime", escape=replace(base, locktime=1))
    shape("locktime-before-version", "stage-5:escape:locktime", escape=replace(base, locktime=1, version=3))
    shape("escape-version", "stage-5:escape:version", escape=replace(base, version=3))


def larger_vault_cases(record, accepted, vault_cases, reader, base58check):
    fixtures = runpy.run_path(str(ROOT / "tests/destination_fixtures.py"))
    hot = fixtures["script_at"](("wpkh", fixtures["Key"](35)))

    def escape_key(scalar, *steps):
        """A ranged Escape cosigner sealed by the reader fixtures, at index 0."""
        chain = b"\x42" * 32
        for step in (*steps, 0):
            scalar, chain = fixtures["child"](scalar, chain, step)
        return fixtures["point"](scalar)

    one = b"\0\x14" + fixtures["hash160"](escape_key(36))
    two = fixtures["compile_script"](("wsh", ("and_v", ("v", ("older", 2016)), (
        "multi", 2, escape_key(36), escape_key(45, 2), escape_key(46, 2)))), lambda key: key)

    for vault, network, threshold, count in reader["LARGER_VAULTS"]:
        report = vault_cases[vault]["report"]
        template = report["template"]
        assert (report["network"], template["threshold"], len(template["node_keys"])) == (network, threshold, count)
        ws = witness_script(template)
        vault_script = p2wsh(ws)
        amounts = (300_000, 500_000)
        total = sum(amounts)
        funding = Tx((Input(bytes(range(32)), sequence=7),),
                     tuple(Output(amount, vault_script) for amount in amounts))
        inputs, maps = zip(*(parent(funding, i, ws) for i in range(len(amounts))))
        coins = tuple((txin, fields, amount) for txin, fields, amount in zip(inputs, maps, amounts))
        refresh = Tx(inputs, (Output(total - 500, vault_script),))
        sweep = Tx(inputs, (Output(total - 500, two if network == "bitcoin" else one),))
        primary = Tx(inputs, (Output(100_000, hot), Output(total - 100_500, vault_script)))
        accepted(vault + "-refresh", refresh, maps, amounts, vault=vault, ws=ws)
        pairs = Pairs(record, vault_cases, ws, base58check, prefix=vault + "-spend")
        pairs.good("", primary, sweep, coins, coins, vault=vault, ws=ws)
        if count == 15:
            wrong = replace(sweep, inputs=(inputs[0], replace(inputs[1], sequence=0xffffffff)))
            pairs.pair("-escape-sequence", pairs.encode(primary, coins), pairs.encode(wrong, coins),
                       vault=vault, reason="stage-3:escape:sequence")
        elif network == "bitcoin":
            record(vault + "-refresh-hint", vault=vault, reason="request:wallet-id-mismatch",
                   data={"refresh": {"wallet_id": "0" * 64, "refresh": b64(psbt(refresh.encode(), maps, [[]]))}})
        elif network == "signet":
            bad_maps = [maps[0], change(maps[1], b"\x03")]
            record(vault + "-refresh-sighash", vault=vault, reason=MEMBER + "sighash-type",
                   payload=psbt(refresh.encode(), bad_maps, [[]]))
        else:
            wrong = replace(refresh, inputs=(inputs[0], replace(inputs[1], sequence=0xffffffff)))
            record(vault + "-refresh-sequence", vault=vault, reason="stage-3:refresh:" + CLASS,
                   payload=psbt(wrong.encode(), maps, [[]]))


def generate(output):
    output.mkdir(parents=True, exist_ok=True)
    requests = output / "requests"
    requests.mkdir(exist_ok=True)
    reader = runpy.run_path(str(ROOT / "tests/generate_reader_sets.py"))
    settings = reader["Cases"](None)
    base58check = reader["base58check"]
    vault_cases = json.loads((ROOT / "tests/reader_sets/cases.json").read_text())
    base = vault_cases[VAULTS[0]]["report"]
    wallet = base["wallet_id"]
    script = witness_script(base["template"])
    assert bytes.fromhex(base["template"]["user_key"]) == bytes.fromhex(settings.points[1])
    vault_script = p2wsh(script)
    cases = {}

    def record(name, *, payload=None, reason=None, vault=VAULTS[0], data=None, special=None, **expected):
        assert name not in cases
        entry = {"vault": vault, **expected}
        if reason is not None:
            entry["refusal"] = reason
            entry["explanation"] = refusal_explanation(reason)
        if special:
            entry["special"] = special
        else:
            request = {"refresh": {"wallet_id": vault_cases[vault]["report"]["wallet_id"],
                                   "refresh": b64(payload)}} if payload is not None else data
            raw = request if isinstance(request, bytes) else (json.dumps(request, separators=(",", ":")) + "\n").encode()
            (requests / (name + ".json")).write_bytes(raw)
        cases[name] = entry

    def accepted(name, tx, inputs, amounts, *, vault=VAULTS[0], ws=script, extra_globals=(), maps=None,
                 **expected):
        report = vault_cases[vault]["report"]
        fields = maps if maps is not None else [[] for _ in tx.outputs]
        record(name, payload=psbt(tx.encode(), inputs, fields, extra_globals), vault=vault,
               display=display_header(report) + display_member(report, tx, amounts, ws,
                   "vault-refresh transaction", base58check),
               digests=[tx.digest(i, ws, amount) for i, amount in enumerate(amounts)], **expected)

    coinbase = Input(b"\0" * 32, 0xffffffff, 0xffffffff, b"\x02\x01\x01")
    funding = Tx((coinbase,), (Output(170_000, vault_script), Output(90_000, vault_script)))
    txin, fields = parent(funding, 0, script)
    tx = Tx((txin,), (Output(165_000, vault_script),))
    raw = tx.encode()
    good = psbt(raw, [fields], [[]])
    accepted(SEED, tx, [fields], [170_000])

    witnessed = Tx((Input(bytes(range(32)), sequence=3),), (Output(20_000, b"\x51"), Output(65_000, vault_script)))
    second, second_fields = parent(witnessed, 1, None)
    both = Tx((txin, second), (Output(100_000, vault_script), Output(112_000, vault_script)))
    derivation = bytes.fromhex(settings.points[2])
    accepted("refresh-two-inputs", both, [fields, second_fields], [170_000, 65_000],
             vault="good-signet", extra_globals=[(b"\xfb", le(0))],
             maps=[[(b"\x01", script)], [(b"\x02" + derivation, b"\x01" * 4)]])
    huge = Tx((coinbase,), (Output(MAX_U64, vault_script), Output(MAX_U64, vault_script)))
    first_big, first_map = parent(huge, 0, None)
    second_big, second_map = parent(huge, 1, None)
    accepted("refresh-wide-sums", Tx((first_big, second_big), huge.outputs),
             [first_map, second_map], [MAX_U64, MAX_U64], vault="good-regtest")
    accepted("fee-cap-equality", replace(tx, outputs=(Output(153_000, vault_script),)), [fields], [170_000])
    accepted("refresh-lock-alternatives", tx, [fields], [170_000], vault="good-lock-alternatives")
    wide = Tx((coinbase,), tuple(Output(10_000, vault_script) for _ in range(25)))
    coins = [parent(wide, i, None) for i in range(25)]
    accepted("refresh-max-inputs", Tx(tuple(c[0] for c in coins[:24]), (Output(239_000, vault_script),)),
             [c[1] for c in coins[:24]], [10_000] * 24, coverage=["refresh-input-bound"])

    def member(name, reason, *, txbytes=raw, inputs=None, outputs=None, exact=None, globals_=(), **expected):
        payload = exact if exact is not None else psbt(txbytes, [fields] if inputs is None else inputs,
                                                       [[]] if outputs is None else outputs, globals_)
        record(name, payload=payload, reason=reason if reason.startswith("stage-") else MEMBER + reason,
               **expected)

    def mutate_output(name, amount, output_script, reason, output_fields=()):
        member(name, reason, txbytes=replace(tx, outputs=(Output(amount, output_script),)).encode(),
               outputs=[output_fields])

    shape = "stage-3:refresh:" + CLASS
    member("refresh-too-many-inputs", shape, txbytes=Tx(tuple(c[0] for c in coins),
           (Output(249_000, vault_script),)).encode(), inputs=[c[1] for c in coins],
           coverage=["refresh-input-bound"])
    member("refresh-version", shape, txbytes=replace(tx, version=1).encode())
    member("refresh-locktime", shape, txbytes=replace(tx, locktime=42).encode())
    member("refresh-sequence", shape, txbytes=replace(tx, inputs=(replace(txin, sequence=0),)).encode())

    member("magic", "psbt-magic", exact=b"tx")
    member("map-nonminimal", "map-framing", exact=MAGIC + b"\xfd\x01\x00" + good[6:])
    member("map-nonminimal-value", "map-framing", exact=good[:7] + b"\xfd" + le(good[7], 2) + good[8:])
    member("map-nonminimal-end", "map-framing", exact=good[:-1] + b"\xfd\x00\x00")
    member("map-truncated", "map-framing", exact=MAGIC + b"\x01\x00\x08\x00")
    member("map-trailing-data", "map-framing", exact=good + b"\xff")
    member("map-missing", "map-counts", exact=good[:-1])
    member("map-extra", "map-counts", exact=good + b"\0")
    member("duplicate-key", "duplicate-key", inputs=[fields + [fields[0]]])
    member("key-data", "key-data", inputs=[[(b"\0\x01", funding.encode()), *fields]])
    member("key-type-input", "key-type", inputs=[fields + [(b"\x02" + derivation, b"\0")]])
    member("key-type-global", "key-type", globals_=[(b"\xfc", b"\0")])
    member("key-type-output", "key-type", outputs=[[(b"\0", script)]])
    member("psbt-version", "psbt-version", globals_=[(b"\xfb", le(2))])
    member("missing-transaction", "missing-transaction", exact=MAGIC + b"\0")
    member("transaction-trailing", "transaction-framing", txbytes=raw + b"\0")
    member("transaction-nonminimal", "transaction-framing", txbytes=raw[:4] + b"\xfd\x01\x00" + raw[5:])
    member("huge-count", "transaction-framing", txbytes=raw[:4] + b"\xff" + le(MAX_U64, 8))
    member("sighash-width", "sighash-value", inputs=[change(fields, b"\x03", b"\x01")])
    member("derivation-point", "bip32-derivation", inputs=[fields + [(b"\x06\x02" + b"\xff" * 32, b"\0" * 4)]])
    member("derivation-width", "bip32-derivation", outputs=[[(b"\x02" + derivation, b"\0" * 5)]])
    member("output-witness-script", "output-witness-script", outputs=[[(b"\x01", b"\x51")]])
    mutate_output("output-witness-script-p2sh", 165_000, b"\xa9\x14" + b"\0" * 20 + b"\x87",
                  "output-witness-script", [(b"\x01", script)])
    member("script-sig", "signed-input", txbytes=replace(tx, inputs=(replace(txin, script=b"\x51"),)).encode())
    member("unsigned-witness", "signed-input", txbytes=tx.encode(((b"\x51",),)))
    # The witness marker also parses as zero legacy inputs and one legacy output.
    # Byte 14 is the competing legacy script length and leaves four locktime bytes.
    witness_txid = txin.txid[:7] + b"\x50" + txin.txid[8:]
    ambiguous = replace(tx, inputs=(replace(txin, txid=witness_txid),)).encode(((b"\x51",),))
    assert ambiguous[14] == len(ambiguous) - 19
    member("unsigned-witness-ambiguous", "signed-input", txbytes=ambiguous)
    member("duplicate-outpoint", "duplicate-outpoint",
           txbytes=Tx((txin, txin), (Output(330_000, vault_script),)).encode(),
           inputs=[fields, fields])
    member("sighash-missing", "sighash-type", inputs=[change(fields, b"\x03")])
    member("sighash-wrong", "sighash-type", inputs=[change(fields, b"\x03", le(0x81))])
    # A parent that differs only in its lock time makes the same outputs under another txid.
    stranger = replace(funding, locktime=1).encode()
    member("non-witness-utxo", "non-witness-utxo", inputs=[change(fields, b"\0", stranger)], coverage=["full-parent"])
    member("non-witness-utxo-missing", "missing-non-witness-utxo", inputs=[change(fields, b"\0")], coverage=["full-parent"])
    member("non-witness-utxo-framing", "non-witness-utxo", inputs=[change(fields, b"\0", funding.encode() + b"\0")],
           coverage=["full-parent"])
    member("non-witness-utxo-vout", "non-witness-utxo", txbytes=replace(tx, inputs=(replace(txin, vout=2),)).encode(),
           coverage=["full-parent"])
    member("non-witness-utxo-amount", "non-witness-utxo",
           inputs=[change(fields, b"\x01", Output(170_001, vault_script).encode())], coverage=["full-parent"])
    member("non-witness-utxo-before-witness-utxo", "non-witness-utxo",
           inputs=[change(change(fields, b"\0", stranger), b"\x01")], coverage=["full-parent"])
    member("witness-utxo-missing", "missing-witness-utxo", inputs=[change(fields, b"\x01")])
    utxo = funding.outputs[0].encode()
    member("witness-utxo-nonminimal", "witness-utxo-framing",
           inputs=[change(fields, b"\x01", utxo[:8] + b"\xfd" + le(utxo[8], 2) + utxo[9:])])
    member("witness-utxo-trailing", "witness-utxo-framing",
           inputs=[change(fields, b"\x01", funding.outputs[0].encode() + b"\0")])
    member("witness-script", "witness-script", inputs=[change(fields, b"\x05", b"\x51")])
    mutate_output("overspend", 170_001, vault_script, "overspend")
    edge_parent = replace(huge, outputs=(Output(MAX_U64, vault_script), Output(0, vault_script)))
    edge_first, edge_first_map = parent(edge_parent, 0, None)
    edge_second, edge_second_map = parent(edge_parent, 1, None)
    member("overspend-wide", "overspend", inputs=[edge_first_map, edge_second_map], outputs=[[], []],
           txbytes=Tx((edge_first, edge_second),
                      (Output(MAX_U64, vault_script), Output(1, vault_script))).encode())
    mutate_output("fee-cap", 152_999, vault_script, "FEE_EXCEEDS_CAP:fee_cap")
    # SPN-26 checks dust after the fee cap, so the dust output keeps the fee at 5,000 sat. The
    # second vault output is a later transaction_class fault that the dust refusal precedes.
    for name, amount in (("dust-output", 329), ("zero-output", 0)):
        member(name, "PSBT_INCONSISTENT:psbt_consistency", outputs=[[], []],
               txbytes=replace(tx, outputs=(Output(165_000 - amount, vault_script), Output(amount, vault_script))).encode())
    member("empty-inputs", "PSBT_INCONSISTENT:psbt_consistency",
           txbytes=Tx((), (Output(0, vault_script),)).encode(), inputs=[])
    member("empty-outputs", "PSBT_INCONSISTENT:psbt_consistency",
           txbytes=replace(tx, outputs=()).encode(), outputs=[])
    member("vault-output-count", "PSBT_INCONSISTENT:transaction_class",
           txbytes=replace(tx, outputs=(Output(100_000, vault_script), Output(65_000, vault_script))).encode(),
           outputs=[[], []])
    foreign = replace(funding, outputs=(Output(170_000, p2wsh(b"\x51")),))
    wrong, wrong_fields = parent(foreign, 0, None)
    member("foreign-input", "UNKNOWN_INPUT:input_ownership",
           txbytes=replace(tx, inputs=(wrong,)).encode(), inputs=[wrong_fields])
    mutate_output("non-vault-output", 165_000, p2wsh(b"\x51"), DEST, [(b"\x01", b"\x51")])
    member("ownership-before-destination", "UNKNOWN_INPUT:input_ownership",
           txbytes=Tx((wrong,), (Output(165_000, b"\x51"),)).encode(), inputs=[wrong_fields])

    encoded = b64(good)
    if not encoded.endswith("="):
        padded = psbt(raw, [fields], [[]], [(b"\xfb", le(0))])
        encoded = b64(padded)
    assert encoded.endswith("=")
    pad = len(encoded) - len(encoded.rstrip("="))
    index = len(encoded) - pad - 1
    noncanonical = encoded[:index] + B64[B64.index(encoded[index]) | 1] + encoded[index + 1:]
    assert base64.b64decode(encoded) == base64.b64decode(noncanonical)
    for name, value in (("base64-trailing-bits", noncanonical), ("base64-missing-padding", encoded.rstrip("=")),
                        ("base64-alphabet", "____"), ("base64-space", "A A="), ("base64-interior-padding", "AA==AAAA")):
        record(name, reason=MEMBER + "base64", data={"refresh": {"wallet_id": wallet, "refresh": value}})

    def request(name, reason, data):
        record(name, reason="request:" + reason, data=data)

    request("invalid-utf8", "invalid-utf8", b"\xff")
    request("invalid-json", "json", b'{"refresh":')
    request("trailing-json", "json-trailing-data", b"{} {}")
    request("duplicate-member", "duplicate-member", b'{"refresh":{},"refresh":{}}')
    request("deep-json", "json-depth", b"[" * 66 + b"0" + b"]" * 66)
    request("unknown-arm", "schema", {"other": {}})
    request("closed-schema", "schema", {"refresh": {"wallet_id": wallet, "refresh": encoded, "pin": ""}})
    request("member-type", "member-type", {"refresh": {"wallet_id": wallet, "refresh": 1.25}})
    request("wallet-id-form", "wallet-id-form", {"refresh": {"wallet_id": wallet.upper(), "refresh": encoded}})
    request("wallet-id-hint", "wallet-id-mismatch", {"refresh": {"wallet_id": "0" * 64, "refresh": encoded}})
    spend = {"wallet_id": wallet, "spend": encoded, "escape": encoded}
    record("spend-unsupported", reason="stage-3:group:self-pair", data={"spend": spend})
    request("removed-escape-bumps", "schema", {"spend": dict(spend, escape_bumps=[])})
    request("removed-clawback", "schema", {"clawback": {"wallet_id": wallet, "clawback": encoded}})
    request("spend-member-type", "member-type", {"spend": dict(spend, escape=[encoded])})

    for name, refusal in (("missing", "missing"), ("directory", "not-regular"), ("inaccessible", "inaccessible"),
                          ("cap-plus-one", "oversized")):
        record(f"request-{name}", reason="request:" + refusal, special=name)
    accepted_case = cases[SEED]
    record("request-cap", special="cap", display=accepted_case["display"], digests=accepted_case["digests"])
    record("request-symlink", special="symlink", display=accepted_case["display"], digests=accepted_case["digests"])
    record("vault-before-request", reason="vault:artifact:manifest.json:missing", special="missing-vault")
    record("vault-revision-four", reason="vault:revision:unsupported", vault="revision-4",
           data={"refresh": {"wallet_id": wallet, "refresh": encoded}})

    fixtures = runpy.run_path(str(ROOT / "tests/destination_fixtures.py"))
    script_at = fixtures["script_at"]
    pair = Pairs(record, vault_cases, script, base58check)
    legacy, witnessed = (txin, fields, 170_000, funding), (second, second_fields, 65_000, witnessed)
    alternate_script = witness_script(vault_cases["good-max-units"]["report"]["template"])
    assert alternate_script != script
    alternate = replace(funding, outputs=(Output(170_000, p2wsh(alternate_script)),))
    spend_cases(pair, script_at, fixtures, ((legacy,), (legacy, witnessed)),
                (*parent(funding, 1, script), 90_000), (*parent(alternate, 0, None), 170_000), derivation)
    destination_cases(pair, script_at, fixtures, ((legacy,), (legacy, witnessed)), derivation)

    def refresh(name, scripts, reason, *, maps=None, coverage=()):
        broken = Tx((txin,), tuple(Output(amount, target) for amount, target in scripts))
        record(name, payload=psbt(broken.encode(), [fields], maps or [[] for _ in scripts]),
               reason=reason, vault="destination-wpkh", coverage=list(coverage))

    refresh_destination_cases(refresh, script_at, fixtures, derivation)
    larger_vault_cases(record, accepted, vault_cases, reader, base58check)
    bips = Path(os.environ["BIP_VECTORS"])
    published = vector_cases(record, bips)
    (output / "cases.json").write_text(json.dumps(cases, indent=2) + "\n")
    (output / "bip143.json").write_text(json.dumps(published, indent=2) + "\n")
    payload = bytes(range(20))
    payees = [
        ("bitcoin", b"\0\x14" + payload, segwit_address("bc", 0, payload)),
        ("regtest", b"\x51\x20" + bytes(range(32)), segwit_address("bcrt", 1, bytes(range(32)))),
        ("signet", b"\x60\x02\xab\xcd", segwit_address("tb", 16, b"\xab\xcd")),
        ("bitcoin", b"\x6a\x01\xff", "6a01ff"),
    ]
    for network in ("bitcoin", "signet", "regtest"):
        for script in (b"\x76\xa9\x14" + payload + b"\x88\xac", b"\xa9\x14" + payload + b"\x87"):
            payees.append((network, script, payee(network, script, base58check)))
    vectors = runpy.run_path(str(ROOT / "tests/destination_vectors.py"))
    rows = [dict(network=network, script=script.hex(), payee=address) for network, script, address in payees]
    rows += list(vectors["address_vectors"](bips))
    (output / "payees.json").write_text(json.dumps(rows, indent=2) + "\n")
    (output / "descriptors.json").write_text(json.dumps(vectors["descriptor_vectors"](bips), indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    generate(parser.parse_args().output)
