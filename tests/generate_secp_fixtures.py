"""Generate reproducible public ECDSA fixtures using OpenSSL via cryptography."""

from hashlib import sha256
import json

from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, utils

ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
FIELD = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F


def signed_example(index):
    scalar = int.from_bytes(sha256(f"secp256k1 fixture key {index}".encode()).digest())
    key = ec.derive_private_key(1 + scalar % (ORDER - 1), ec.SECP256K1())
    digest = sha256(f"secp256k1 fixture digest {index}".encode()).digest()
    r, s = utils.decode_dss_signature(
        key.sign(digest, ec.ECDSA(utils.Prehashed(hashes.SHA256()), deterministic_signing=True))
    )
    s = min(s, ORDER - s)
    signature = utils.encode_dss_signature(r, s)
    # Verify the re-encoded low-S signature independently as well.
    key.public_key().verify(signature, digest, ec.ECDSA(utils.Prehashed(hashes.SHA256())))
    return key.public_key(), digest, signature


def encoded_point(point, form=serialization.PublicFormat.CompressedPoint):
    return point.public_bytes(serialization.Encoding.X962, form)


def fixtures():
    for index in range(1, 4):
        point, digest, signature = signed_example(index)
        key = encoded_point(point)
        yield (f"good {index}", key, signature, digest, "ok")

    point, digest, signature = signed_example(1)
    key = encoded_point(point)
    r, s = utils.decode_dss_signature(signature)
    extra_zero = (
        bytes([0x30, signature[1] + 1, 0x02, signature[3] + 1, 0]) + signature[4:]
    )
    wrong_tag = bytes([0x31]) + signature[1:]
    assert len(signature) < 72 and 1 <= (s ^ 1) <= ORDER // 2 and 1 <= (r ^ 1) < ORDER
    assert pow(7, (FIELD - 1) // 2, FIELD) == FIELD - 1  # x = 0 has no point.
    yield ("flipped R bit", key, utils.encode_dss_signature(r ^ 1, s), digest, "verify-failed")
    yield ("flipped S bit", key, utils.encode_dss_signature(r, s ^ 1), digest, "verify-failed")
    yield ("flipped digest bit", key, bytes(signature),
           bytes([digest[0] ^ 1]) + digest[1:], "verify-failed")
    yield ("high-S twin", key, utils.encode_dss_signature(r, ORDER - s), digest, "high-s")
    yield ("zero S", key, utils.encode_dss_signature(r, 0), digest, "invalid-scalar")
    yield ("extra R padding", key, extra_zero, digest, "not-strict-der")
    yield ("long-form length", key, b"\x30\x81" + signature[1:], digest, "not-strict-der")
    yield ("trailing byte", key, signature + b"\0", digest, "not-strict-der")
    yield ("wrong tag", key, wrong_tag, digest, "not-strict-der")
    yield ("73 bytes", key, signature.ljust(73, b"\0"), digest, "signature-too-long")
    yield ("empty signature", key, b"", digest, "not-strict-der")
    yield ("off-curve key", b"\x02" + bytes(32), signature, digest, "key-not-on-curve")
    yield ("wrong key prefix", b"\x04" + key[1:], signature, digest, "bad-key-prefix")
    yield ("uncompressed key", encoded_point(point, serialization.PublicFormat.UncompressedPoint),
           signature, digest, "bad-key-length")
    yield ("short digest", key, signature, digest[:-1], "bad-digest-length")
    yield ("long digest", key, signature, digest + b"\0", "bad-digest-length")


if __name__ == "__main__":
    print(json.dumps([
        {"name": name, "key": key.hex(), "signature": sig.hex(),
         "digest": digest.hex(), "status": status}
        for name, key, sig, digest, status in fixtures()
    ], indent=2))
