import Node.Argon2
import Node.TaggedHash
import Verifier.Encoding

namespace Node.Carrier

private def identity (digest : @& ByteArray) : IO Nat :=
  TaggedHash.withTaggedHash "btc-policy/vault-node/arm-carrier/v0" digest fun id =>
    pure (Verifier.Encoding.bigValue id)

def stretch (params : Argon2.Params) (salt digest : @& ByteArray) : IO Nat :=
  Argon2.withDigest params digest salt ByteArray.empty ByteArray.empty identity

def singleton (digest : @& ByteArray) : IO Nat := identity digest

def signatureTag (der : @& ByteArray) : IO Nat :=
  TaggedHash.withTaggedHash "btc-policy/vault-node/arm-signature/v0" der fun tag =>
    pure (Verifier.Encoding.bigValue tag)

def claimTag (tag : Nat) : IO Nat :=
  let bytes := ByteArray.mk ((List.range 32).reverse.map
    (fun i => UInt8.ofNat (tag >>> (8 * i)))).toArray
  TaggedHash.withTaggedHash "btc-policy/outer-stale-claim/v0" bytes fun hash =>
    pure (Verifier.Encoding.bigValue hash)

end Node.Carrier
