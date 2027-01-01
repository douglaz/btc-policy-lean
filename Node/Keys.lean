import Node.Envelope
import Verifier.BIP32

namespace Node.Keys

open Configuration (Error)

def generate : ExceptT Error IO Secret.Key := do
  let some key ← Secret.generateKey | throw .keyLock
  return key

/-- Deterministic draw for the enrollment tests. `loadKey` consumes each draw in place. -/
def generateFrom (draw : BaseIO (Option ByteArray)) : ExceptT Error IO Secret.Key := do
  for _ in [:64] do
    let some scalar ← draw | throw .keyLock
    match ← Secret.loadKey scalar with
    | .ok key => return key
    | .error 1 => continue
    | .error _ => throw .keyLock
  throw .keyLock

/-- What the parent secret leaves behind: its public key, and the signing key. -/
structure Made where
  parentPublic : ByteArray
  signing : Secret.Key

/-- One unhardened step to child 0. `key` holds the parent's secret before it and the child's after
    it, and `publicKey` is the parent's public key. The MAC and the tweak are functions of public values
    alone; the scalars stay in the shim. `none` is a child BIP-32 declares invalid. -/
private def step (mac : ByteArray → ByteArray → ByteArray) (key : Secret.Key) (publicKey chain : ByteArray) :
    BaseIO (Option ByteArray) := do
  let digest := mac chain (publicKey ++ Verifier.ExtendedPublicKey.serializeChildNumber 0)
  return if ← Secret.advanceKey key (digest.extract 0 32) then some (digest.extract 32 64) else none

private def publicOf (key : Secret.Key) : ExceptT Error IO ByteArray := do
  let some bytes ← Secret.publicKey key | throw .keyPublic
  return bytes

/-- `MAN-16`: the signing key is the `/0/0` child of the parent secret `draw` gives. Both steps
    overwrite the parent in its locked memory, so it is gone when this returns. An invalid child
    discards everything and draws another parent; no other child number is ever taken. -/
def make (draw : ExceptT Error IO Secret.Key) (mac : ByteArray → ByteArray → ByteArray := Verifier.hmacSha512) :
    ExceptT Error IO Made := do
  for _ in [:64] do
    let key ← draw
    let parentPublic ← publicOf key
    let some chain ← step mac key parentPublic Verifier.ExtendedPublicKey.guardianChainCode | continue
    let some _ ← step mac key (← publicOf key) chain | continue
    return { parentPublic, signing := key }
  throw .keyLock

end Node.Keys
