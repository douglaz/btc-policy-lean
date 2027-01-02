"""Independent destination descriptors and scripts for public fixtures."""

from dataclasses import dataclass
from hashlib import sha256
import hmac

from Crypto.Hash import RIPEMD160
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
HARD = 1 << 31
VERSIONS = {"bitcoin": 0x0488B21E, "signet": 0x043587CF, "regtest": 0x043587CF}

def point(scalar):
    return ec.derive_private_key(scalar, ec.SECP256K1()).public_key().public_bytes(
        Encoding.X962, PublicFormat.CompressedPoint)

def hash160(data):
    return RIPEMD160.new(sha256(data).digest()).digest()

def child(scalar, chain, index):
    material = b"\0" + scalar.to_bytes(32, "big") if index >= HARD else point(scalar)
    mac = hmac.digest(chain, material + index.to_bytes(4, "big"), "sha512")
    tweak = int.from_bytes(mac[:32], "big")
    assert tweak < ORDER and (scalar + tweak) % ORDER
    return (scalar + tweak) % ORDER, mac[32:]

def step_text(index):
    return str(index % HARD) + ("'" if index >= HARD else "")

@dataclass(frozen=True)
class Key:
    scalar: int
    steps: tuple = ()
    wildcard: str = ""
    extended: bool = False
    origin: str = ""

    @property
    def chain(self):
        return sha256(f"destination test chain {self.scalar}".encode()).digest()

    def text(self, network, base58check):
        if self.extended:
            material = base58check(VERSIONS[network].to_bytes(4, "big") + bytes(9)
                                   + self.chain + point(self.scalar))
        else:
            material = point(self.scalar).hex()
        steps = ["<" + ";".join(map(step_text, step)) + ">" if isinstance(step, tuple)
                 else step_text(step) for step in self.steps]
        if self.wildcard:
            steps.append(self.wildcard)
        return self.origin + "/".join([material, *steps])

    def at(self, branch, index):
        scalar, chain = self.scalar, self.chain
        steps = [step[branch] if isinstance(step, tuple) else step for step in self.steps]
        if self.wildcard:
            steps.append(index + (HARD if self.wildcard == "*h" else 0))
        for step in steps:
            scalar, chain = child(scalar, chain, step)
        return point(scalar)

def render(tree, network, base58check):
    if isinstance(tree, Key):
        return tree.text(network, base58check)
    if isinstance(tree, int):
        return str(tree)
    op, *args = tree
    terms = [render(arg, network, base58check) for arg in args]
    if op == "v":
        return "v:" + terms[0]
    return f"{op}({','.join(terms)})"

def number(value):
    if value == 0:
        return b"\0"
    if 1 <= value <= 16:
        return bytes([0x50 + value])
    magnitude = value.to_bytes((value.bit_length() + 8) // 8, "little")
    return bytes([len(magnitude)]) + magnitude

def compile_script(tree, resolve):
    op, *args = tree
    if op == "pk":
        return b"\x21" + resolve(args[0]) + b"\xac"
    if op == "pkh":
        return b"\x76\xa9\x14" + hash160(resolve(args[0])) + b"\x88\xac"
    if op == "wpkh":
        return b"\0\x14" + hash160(resolve(args[0]))
    if op in ("multi", "sortedmulti"):
        threshold, *keys = args
        keys = list(map(resolve, keys))
        if op == "sortedmulti":
            keys.sort()
        return number(threshold) + b"".join(b"\x21" + key for key in keys) + number(len(keys)) + b"\xae"
    if op in ("older", "after"):
        return number(args[0]) + (b"\xb2" if op == "older" else b"\xb1")
    child_script = compile_script(args[0], resolve)
    if op == "sh":
        return b"\xa9\x14" + hash160(child_script) + b"\x87"
    if op == "wsh":
        return b"\0\x20" + sha256(child_script).digest()
    if op == "v":
        verified = {0xac: b"\xad", 0xae: b"\xaf"}.get(child_script[-1])
        return child_script[:-1] + verified if verified else child_script + b"\x69"
    right = compile_script(args[1], resolve)
    if op == "and_v":
        return child_script + right
    assert op == "or_i"
    return b"\x63" + child_script + b"\x67" + right + b"\x68"

def script_at(tree, branch=0, index=0):
    return compile_script(tree, lambda key: key.at(branch, index))

# An escape wallet that `MAN-51` admits on mainnet.
RANGED = ("wsh", ("and_v", ("v", ("older", 2016)), ("multi", 2, *(
    Key(scalar, (2, 3), "*", True, f"[{scalar:08x}/84'/0'/0']") for scalar in (101, 108, 109)))))

TWO_PATHS = ("wpkh", Key(102, ((0, 1), 7), "*", True))
THREE_PATHS = ("wsh", ("multi", 2, Key(103, (4, (0, 1, 2)), "*", True),
                        Key(104, ((10, 11, 12), 8), "*", True), Key(105)))
FIXED = ("pkh", Key(106, (1, 8), extended=True))
HOT = ("wpkh", Key(107))

UNSORTED = tuple(sorted((Key(110), Key(111), Key(112)), key=lambda key: point(key.scalar), reverse=True))

FORMS = {
    "wpkh": ("bitcoin", HOT, 0, 0),
    "multipath-two": ("signet", TWO_PATHS, 1, 0),
    "multipath-three": ("regtest", THREE_PATHS, 2, 3),
    "wsh-pk": ("bitcoin", ("wsh", ("pk", Key(113, extended=True))), 0, 0),
    "wsh-pkh": ("signet", ("wsh", ("pkh", Key(114))), 0, 0),
    "wsh-sortedmulti": ("bitcoin", ("wsh", ("sortedmulti", 2, *UNSORTED)), 0, 0),
    "wsh-older": ("bitcoin", ("wsh", ("older", 128)), 0, 0),
    "wsh-after": ("bitcoin", ("wsh", ("after", 16)), 0, 0),
    "wsh-and-v": ("regtest", ("wsh", ("and_v", ("v", ("pk", Key(115))),
                                        ("pkh", Key(116)))), 0, 0),
    "wsh-or-i": ("bitcoin", ("wsh", ("or_i", ("and_v", ("v", ("older", 255)),
                                                     ("pk", Key(117))),
                                           ("and_v", ("v", ("multi", 1, Key(118), Key(119))),
                                                     ("after", 1)))), 0, 0),
    "sh-wpkh": ("regtest", ("sh", ("wpkh", Key(120, (2,), "*", True))), 0, 1),
    "sh-wsh": ("signet", ("sh", ("wsh", ("pk", Key(121)))), 0, 0),
    "sh-sortedmulti": ("bitcoin", ("sh", ("sortedmulti", 2, *UNSORTED)), 0, 0),
    "bare-pk": ("bitcoin", ("pk", Key(122)), 0, 0),
    "bare-pkh": ("regtest", FIXED, 0, 0),
    "bare-multi": ("bitcoin", ("multi", 1, *UNSORTED), 0, 0),
    "bare-sortedmulti": ("signet", ("sortedmulti", 2, *UNSORTED), 0, 0),
}

def seal(cases, base58check, name, network, hot, bound=3, coverage=95):
    """A revision-5 vault: the ranged Escape wallet plus the given Hot destinations."""
    def descriptor(tree):
        return cases.checksummed(render(tree, network, base58check))

    def edit(manifest):
        manifest.update(escape_descriptor=descriptor(RANGED), max_derivation_index=bound,
                        hot_allowlist=sorted(map(descriptor, hot)), escape_coverage_pct=coverage)

    cases.case(name, "accepted", network=network, edit=edit)

def vaults(cases, base58check):
    """Each destination form is a Hot allowlist entry beside the plain Hot key.
    The Escape is always the ranged wallet that `MAN-28` admits."""
    for name, (network, tree, _, _) in FORMS.items():
        seal(cases, base58check, "destination-" + name, network,
             tuple({tree, HOT}), bound=0 if tree == FIXED else 3)
    seal(cases, base58check, "destination-coverage-floor", "bitcoin", (HOT,), coverage=51)
