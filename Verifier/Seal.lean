import Verifier.ArtifactSchema
import Verifier.Bytes
import Verifier.Encoding
import Verifier.SHA256

namespace Verifier.Seal

open Encoding

/-- A public fixed-width field checked before narrowing. -/
private def uint (width : Nat) (value : Int) : Option ByteArray := do
  guard (0 ≤ value && value.toNat < 256^width)
  return le width value.toNat

private def key (text : String) (width : Nat) : Option ByteArray := do
  let bytes ← hexDecode text
  guard (bytes.size == width && hexEncode bytes == text)
  return bytes

private def strings (values : Array String) : Option ByteArray := do
  let bytes := values.toList.map String.toUTF8
  guard (bytes.length < 2^32 && bytes.all (·.size < 2^32))
  return list bytes

private def member (node : ArtifactSchema.Node) : Option ByteArray := do
  return (← uint 2 node.nodeId) ++ (← key node.signingPubkey 33) ++
    (← key node.channelPubkey 33) ++ (← strings node.endpoints)

/-- MAN-2 after descriptor, allowlist, endpoint and member normalization checks.
    Node-local timing values and round-two signatures are outside this preimage. -/
def preimage (m : ArtifactSchema.Manifest) (network : Nat) : Option ByteArray := do
  guard (m.protocolVersion == Int.ofNat wireRevision && network ≥ 1 && network ≤ 3)
  let wallet ← key m.walletId 32
  let coordinator ← key m.coordinatorAuthPubkey 33
  let escape := m.escapeDescriptor.toUTF8
  guard (escape.size < 2^32 && m.nodes.size < 2^32)
  let body ← m.nodes.toList.mapM member
  return wallet ++ le 4 wireRevision ++ coordinator ++ (← uint 8 m.maxMsgBytes) ++
    (← uint 8 m.hotMaxPerTx) ++ (← uint 8 m.hotMaxPerWindow) ++ (← uint 8 m.hotWindowSecs) ++
    (← strings m.hotAllowlist) ++ framed escape ++ (← uint 4 m.maxDerivationIndex) ++
    (← uint 8 m.escapeFeerateFloor) ++ (← uint 1 m.escapeCoveragePct) ++ le 1 network ++
    (← uint 4 m.policyVersion) ++ (← uint 8 m.refreshMinIntervalSecs) ++ (← uint 8 m.refreshMaxFeerate) ++
    body.foldl (· ++ ·) (le 4 m.nodes.size)

def digest (m : ArtifactSchema.Manifest) (network : Nat) : Option ByteArray :=
  (preimage m network).map (taggedHash "btc-policy/manifest/v0")

/-- MAN-6 uses the same revision and preserves the endorsed endpoint preference order. -/
def endorsement (wallet manifest : ByteArray) (node : ArtifactSchema.Node) : Option ByteArray := do
  guard (wallet.size == 32 && manifest.size == 32)
  let message := wallet ++ manifest ++ (← uint 2 node.nodeId) ++ (← key node.channelPubkey 33) ++
    le 4 wireRevision ++ (← strings node.endpoints)
  return taggedHash "btc-policy/channel-endorsement/v0" message

end Verifier.Seal
