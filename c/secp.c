#define _DEFAULT_SOURCE
#include <lean/lean.h>
#include <pthread.h>
#include <secp256k1.h>
#include <string.h>

enum status {
    OK = 0,
    BAD_KEY_LENGTH,
    BAD_KEY_PREFIX,
    KEY_NOT_ON_CURVE,
    SIGNATURE_TOO_LONG,
    NOT_STRICT_DER,
    HIGH_S,
    BAD_DIGEST_LENGTH,
    VERIFY_FAILED,
    INVALID_SCALAR,
    CONTEXT_FAILED
};

static pthread_once_t context_once = PTHREAD_ONCE_INIT;
static const secp256k1_context *context;

static void init_context(void)
{
    secp256k1_selftest();
    context = secp256k1_context_static;
}

static int context_ready(void)
{
    return pthread_once(&context_once, init_context) == 0 && context != NULL;
}

static uint32_t parse_point(secp256k1_pubkey *point, b_lean_obj_arg key)
{
    if (lean_sarray_size(key) != 33)
        return BAD_KEY_LENGTH;
    const unsigned char *bytes = lean_sarray_cptr(key);
    if (bytes[0] != 2 && bytes[0] != 3)
        return BAD_KEY_PREFIX;
    return secp256k1_ec_pubkey_parse(context, point, bytes, 33) ? OK : KEY_NOT_ON_CURVE;
}

static uint32_t parse_signature(secp256k1_ecdsa_signature *sig, b_lean_obj_arg signature)
{
    size_t length = lean_sarray_size(signature);
    if (length > 72)
        return SIGNATURE_TOO_LONG;
    const unsigned char *bytes = lean_sarray_cptr(signature);
    if (length == 0 || !secp256k1_ecdsa_signature_parse_der(context, sig, bytes, length))
        return NOT_STRICT_DER;
    if (secp256k1_ecdsa_signature_normalize(context, NULL, sig))
        return HIGH_S;

    // The DER parser can succeed with an invalid scalar represented as zero.
    unsigned char compact[64];
    secp256k1_ecdsa_signature_serialize_compact(context, compact, sig);
    unsigned char r = 0, s = 0;
    for (size_t i = 0; i < 32; ++i) {
        r |= compact[i];
        s |= compact[32 + i];
    }
    explicit_bzero(compact, sizeof(compact));
    return r != 0 && s != 0 ? OK : INVALID_SCALAR;
}

LEAN_EXPORT uint32_t verifier_secp_check_point(b_lean_obj_arg key)
{
    secp256k1_pubkey point;
    return context_ready() ? parse_point(&point, key) : CONTEXT_FAILED;
}

LEAN_EXPORT uint32_t verifier_secp_check_signature(b_lean_obj_arg signature)
{
    secp256k1_ecdsa_signature sig;
    uint32_t status = context_ready() ? parse_signature(&sig, signature) : CONTEXT_FAILED;
    explicit_bzero(&sig, sizeof(sig));
    return status;
}

LEAN_EXPORT uint32_t verifier_secp_verify(b_lean_obj_arg key, b_lean_obj_arg signature,
                                         b_lean_obj_arg digest)
{
    if (lean_sarray_size(digest) != 32)
        return BAD_DIGEST_LENGTH;
    if (!context_ready())
        return CONTEXT_FAILED;
    secp256k1_pubkey point;
    uint32_t status = parse_point(&point, key);
    if (status != OK)
        return status;
    secp256k1_ecdsa_signature sig;
    status = parse_signature(&sig, signature);
    if (status == OK)
        status = secp256k1_ecdsa_verify(context, &sig, lean_sarray_cptr(digest), &point)
            ? OK : VERIFY_FAILED;
    explicit_bzero(&sig, sizeof(sig));
    return status;
}

/* Lean representation of Except UInt32 ByteArray. */
LEAN_EXPORT lean_obj_res verifier_secp_tweak_add(b_lean_obj_arg key, b_lean_obj_arg tweak)
{
    enum { BAD_TWEAK_LENGTH = 11, NOT_DERIVABLE, SERIALIZATION_FAILED };
    secp256k1_pubkey point;
    uint32_t status;
    if (lean_sarray_size(tweak) != 32) {
        status = BAD_TWEAK_LENGTH;
    } else if (!context_ready()) {
        status = CONTEXT_FAILED;
    } else {
        status = parse_point(&point, key);
        if (status == OK) {
            if (!secp256k1_ec_pubkey_tweak_add(context, &point, lean_sarray_cptr(tweak))) {
                status = NOT_DERIVABLE;
            } else {
                size_t length = 33;
                lean_obj_res bytes = lean_alloc_sarray(1, length, length);
                if (secp256k1_ec_pubkey_serialize(context, lean_sarray_cptr(bytes), &length,
                                                  &point, SECP256K1_EC_COMPRESSED) && length == 33) {
                    lean_obj_res result = lean_alloc_ctor(1, 1, 0);
                    lean_ctor_set(result, 0, bytes);
                    return result;
                }
                lean_dec(bytes);
                status = SERIALIZATION_FAILED;
            }
        }
    }
    lean_obj_res result = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(result, 0, lean_box_uint32(status));
    return result;
}
