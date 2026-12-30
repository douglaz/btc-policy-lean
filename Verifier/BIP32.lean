import Verifier.Base58
import Verifier.HMAC
import Verifier.RIPEMD160
import Verifier.Secp

namespace Verifier.ExtendedPublicKey

inductive DerivationError where
  | notDerivable
  | badChainCodeLength
  | depthOverflow
  | shim (error : Secp.Error)
  deriving BEq, Repr

instance : ToString DerivationError where
  toString
    | .notDerivable => "not-derivable"
    | .badChainCodeLength => "bad-chain-code-length"
    | .depthOverflow => "depth-overflow"
    | .shim error => toString error

/-- `MAN-16`: the guardian chain code, one public constant for every guardian. -/
def guardianChainCode : ByteArray := sha256 "btc-policy/guardian-chain-code/v0".toUTF8

/-- BIP32 CKDpub. Hardened indices and unusable tweaks yield `notDerivable`. -/
def deriveChild (parent : ExtendedPublicKey) (index : UInt32) :
    Except DerivationError ExtendedPublicKey := do
  if index >= 0x80000000 then throw .notDerivable
  if parent.depth == 255 then throw .depthOverflow
  if parent.chainCode.size != 32 then throw .badChainCodeLength
  let digest := hmacSha512 parent.chainCode (parent.key ++ serializeChildNumber index)
  let key ← (Secp.tweakAdd parent.key (digest.extract 0 32)).mapError fun
    | .notDerivable => .notDerivable
    | .shim error => .shim error
  return { flavor := parent.flavor, key, chainCode := digest.extract 32 64,
           depth := parent.depth + 1, parentFingerprint := (hash160 parent.key).extract 0 4,
           childNumber := index }

/-- Derive the fixed prefix once. Call `deriveChild` on the result for each variable index. -/
def derivePath (parent : ExtendedPublicKey) (steps : Array UInt32) :
    Except DerivationError ExtendedPublicKey := do
  let mut current := parent
  for step in steps do
    current ← current.deriveChild step
  return current

end Verifier.ExtendedPublicKey
