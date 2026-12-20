"""Exercise the WIR-6 signature profile against independent public data."""

from collections import Counter
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys

from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature

HALF_ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141 // 2
FIXTURES = Path("tests/secp_fixtures.json")
VECTORS = "testvectors_v1/ecdsa_secp256k1_sha256_test.json"


@dataclass(frozen=True)
class Case:
    name: str
    expected: str
    request: tuple[str, ...]


def fixture_cases():
    point_errors = {"bad-key-length", "bad-key-prefix", "key-not-on-curve"}
    signature_errors = {"not-strict-der", "signature-too-long", "high-s", "invalid-scalar"}
    for fixture in json.loads(FIXTURES.read_bytes()):
        name, key, signature, digest, status = (fixture[field] for field in
                                               ("name", "key", "signature", "digest", "status"))
        yield Case(name + " point check", status if status in point_errors else "ok",
                   ("point", key))
        yield Case(name + " signature check", status if status in signature_errors else "ok",
                   ("signature", signature))
        yield Case(name, status, ("digest", key, signature, digest))


def wycheproof_verdict(test):
    # WIR-6 (08-wire-contract.md:60-70) requires strict DER, at most 72 bytes
    # and low-S. Preserve published "invalid", including BER/lax tests.
    if test["result"] == "invalid":
        return "refused", "invalid"
    if test["result"] == "acceptable":
        # The pinned file has no acceptable cases. The BER/legacy cases that
        # could carry that result are refused for their encoding under WIR-6.
        if set(test["flags"]) & {"BerEncodedSignature", "InvalidEncoding", "MissingZero"}:
            return "refused", "acceptable encoding"
        raise ValueError(f"no WIR-6 mapping for acceptable tcId {test['tcId']}")
    if test["result"] != "valid":
        raise ValueError(f"unknown result for tcId {test['tcId']}")
    signature = bytes.fromhex(test["sig"])
    _, s = decode_dss_signature(signature)
    # The published result tests ECDSA without the low-S restriction. Read S
    # independently and require the explicit refusal on every high-S case.
    if s > HALF_ORDER:
        return "high-s", "valid high-S"
    if not 1 <= s or not 1 <= len(signature) <= 72:
        raise ValueError(f"published valid tcId {test['tcId']} violates WIR-6 unexpectedly")
    return "ok", "valid low-S"


def wycheproof_cases():
    path = Path(os.environ["WYCHEPROOF_VECTORS"]) / VECTORS
    vectors = json.loads(path.read_bytes())
    if (vectors["algorithm"], vectors["schema"]) != ("ECDSA", "ecdsa_verify_schema_v1.json"):
        raise ValueError("wrong Wycheproof vector family")
    ids = set()
    counts = Counter()
    for group in vectors["testGroups"]:
        point = group["publicKey"]
        if (point["curve"], group["sha"]) != ("secp256k1", "SHA-256"):
            raise ValueError("wrong Wycheproof curve or hash")
        key = f"{2 + (int(point['wy'], 16) & 1):02x}{int(point['wx'], 16):064x}"
        for test in group["tests"]:
            case_id = test["tcId"]
            if case_id in ids:
                raise ValueError(f"duplicate Wycheproof tcId {case_id}")
            ids.add(case_id)
            expected, category = wycheproof_verdict(test)
            counts[category] += 1
            yield Case(f"Wycheproof tcId {case_id}", expected, ("message", key, test["sig"], test["msg"]))
    if len(ids) != vectors["numberOfTests"] or len(ids) != 476:
        raise ValueError("incorrect Wycheproof vector count")
    print("Wycheproof cases: " + ", ".join(f"{kind} {count}" for kind, count in sorted(counts.items())))


def check(cases):
    requests = "".join("\t".join(case.request) + "\n" for case in cases)
    process = subprocess.run([".lake/build/bin/secpVectors"], input=requests,
                             stdout=subprocess.PIPE, text=True, check=True)
    lines = process.stdout.splitlines()
    if len(lines) != len(cases):
        raise ValueError(f"secp runner printed {len(lines)} results for {len(cases)} requests")
    refusals = {"bad-key-length", "bad-key-prefix", "key-not-on-curve", "signature-too-long",
                "not-strict-der", "high-s", "bad-digest-length", "verify-failed", "invalid-scalar"}
    for case, actual in zip(cases, lines, strict=True):
        if actual != case.expected and not (case.expected == "refused" and actual in refusals):
            raise ValueError(f"secp mismatch: {case.name}: expected {case.expected}, got {actual}")
    print(f"{len(cases)} secp checks passed")


def main():
    fixture_vectors = list(fixture_cases())
    if len(sys.argv) == 2:
        selected = [case for case in fixture_vectors if case.name == sys.argv[1]]
        if len(selected) != 1:
            raise ValueError(f"unknown secp control case: {sys.argv[1]}")
        check(selected)
    else:
        generated = subprocess.check_output([sys.executable, "-I", "tests/generate_secp_fixtures.py"])
        if generated != FIXTURES.read_bytes():
            raise ValueError("OpenSSL-backed fixture generator output changed")
        print("OpenSSL-backed fixture generator reproduced the fixture bytes")
        check(fixture_vectors + list(wycheproof_cases()))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
