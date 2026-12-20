import Node.Config
import Verifier.Validate
import Verifier.CoreTransaction
import S25Core.Node

namespace Node.S25Config

open Verifier

/-- The registration signer and receiver use one BIP143 preimage and the
    native node shim. The key stays in its locked handle. -/
def nodeCrypto (key : Secret.Key) (signer : S25.Digest) (user : ByteArray) : S25.Crypto := {
  commitHash := CoreTransaction.commitmentHash
  txid := CoreTransaction.txid
  userSigHash := CoreTransaction.userSignatureHash
  signingMessage := fun tx fact index =>
    ((CoreTransaction.signingDigest tx fact index).map Encoding.bigValue).getD 0
  verifyUser := fun digest signature => Secret.verifyShare user (Encoding.be 32 digest) signature
  verifyShare := fun publicKey digest signature =>
    Secret.verifyShare (Encoding.be 33 publicKey) (Encoding.be 32 digest) signature
  signShare := fun publicKey digest =>
    if publicKey == signer then Secret.signShare key (Encoding.be 32 digest) else none
  checkCoordinator := fun _ _ => false
  carrierHash := fun _ => 0
  signatureTag := fun _ => 0
  claimTag := id
  pinVerdict := fun _ => .invalid }

private def scriptBytes (bytes : ByteArray) : S25.Bytes := bytes.data.toList

private def destinationScripts (descriptor : String) (maxIndex : Nat) :
    Except Configuration.Error (List S25.Bytes) := do
  let fail := Configuration.Error.sharedManifest "destination_script"
  let parsed ← (DescriptorGrammar.parse descriptor).mapError (fun _ => fail)
  let mut scripts := []
  for path in DestinationScript.expand parsed.output do
    if let some prepared ← path.prepare.mapError (fun _ => fail) then
      let count := if path.wildcard then min (maxIndex + 1) (2^31) else 1
      for index in [:count] do
        if let some script ← (prepared.derive index).mapError (fun _ => fail) then
          scripts := scriptBytes script :: scripts
  return scripts.reverse

/-- A sealed key and a pinned endpoint as the core compares them. -/
def keyDigest (key : ByteArray) : S25.Digest := Encoding.bigValue key
def endpointDigest (endpoint : String) : S25.Digest := Encoding.bigValue endpoint.toUTF8

/-- The form the manifest pins: every node's channel key with its endpoints when they are
    routable, and plaintext loopback otherwise. Startup refuses a manifest that mixes them. -/
def transport (nodes : List Configuration.Peer) : S25.Transport :=
  let routable := fun endpoint => SocketAddress.form endpoint == some .routable
  if nodes.isEmpty || !nodes.all (·.endpoints.all routable) then .loopback else
    .routable (nodes.map fun peer =>
      ⟨peer.id, keyDigest ((DescriptorGrammar.compressedPoint peer.channelKey).getD .empty),
        peer.endpoints.map endpointDigest⟩)

/-- The link an escape-operator session runs on: this machine, or the one endpoint with the
    TLS key pinned for it. -/
def operatorLink (operator : Configuration.EscapeOperator) : S25.Link :=
  match operator.tlsKey with
  | none => .loopback
  | some key => .mutualTls (endpointDigest operator.endpoint) (keyDigest key)

def policy (sealed : LiveVault) (localConfig : Configuration.Loaded) :
    Except Configuration.Error S25.Policy := do
  let some witness := decodeTemplate sealed.template | throw .descriptorRecovery
  let members ← sealed.template.nodeKeys.zipIdx.mapM fun (key, id) =>
    match hexDecode key with
    | some bytes => pure ({ node := id, signer := Encoding.bigValue bytes } : S25.Member)
    | none => throw Configuration.Error.descriptorKey
  let escapeScripts ← destinationScripts sealed.escapeDescriptor sealed.maxDerivationIndex
  let hot ← (sealed.allowlist.toList.filter (· != sealed.escapeDescriptor)).mapM
    (destinationScripts · sealed.maxDerivationIndex)
  return {
    wallet := Encoding.bigValue sealed.walletId
    policyVersion := sealed.policyVersion
    members
    threshold := sealed.template.threshold
    vaultScripts := [(scriptBytes (p2wsh witness), scriptBytes witness)]
    escapeScripts
    hotScripts := hot.flatten
    hold := localConfig.holdSecs
    slack := localConfig.combineSlack
    duressDelay := localConfig.duressDelay
    epsilon := localConfig.epsilon
    deliveryHorizon := localConfig.deliveryHorizon
    maxAge := localConfig.maxAge
    hotWindow := sealed.hotWindowSecs
    hotMaxTx := sealed.hotMaxPerTx
    hotMaxWindow := sealed.hotMaxPerWindow
    refreshAge := sealed.refreshMinIntervalSecs
    refreshRate := sealed.refreshMaxFeerate
    escapeCoverage := sealed.escapeCoveragePct
    escapeFloor := sealed.escapeFeerateFloor
    maxMessage := sealed.maxMsgBytes.toNat
    transport := transport ((localConfig.channel.map (·.nodes)).getD [])
    escapeOperator := localConfig.escapeOperator.map fun op => ⟨op.recipient, operatorLink op⟩ }

def limits (channel : Configuration.Channel) : S25.Limits :=
  { candidates := channel.maxActiveCandidates
    candidateBytes := channel.maxCandidateStoreBytes
    channelPermits := channel.maxConcurrentRequests.toNat }

def checked (policy : S25.Policy) (id : Nat) (limits : S25.Limits) (crypto : S25.Crypto) :
    Except Configuration.Error S25.Config :=
  match memberAt : (policy.members.drop id).head? with
  | none => .error .ownId
  | some member =>
    if valid : policy.valid = true then
      .ok ⟨policy, member, limits, crypto, valid, List.mem_of_mem_drop (List.mem_of_head? memberAt)⟩
    else .error (.sharedManifest "s25_policy")

def fromValidated (localConfig : Configuration.Loaded) (sealed : LiveVault) (crypto : S25.Crypto) :
    Except Configuration.Error S25.Config := do
  let some channel := localConfig.channel | throw .channelMissing
  checked (← policy sealed localConfig) channel.id (limits channel) crypto

/-- Cryptographic capabilities and the PIN slots come from the guardian that holds them.
    Public policy and local limits come from the same validated startup document. -/
def parse (input : ByteArray) (crypto : S25.Crypto) (pinSlots : Configuration.PinSlots) :
    Except Configuration.Error S25.Config := do
  let (localConfig, sealed) ← Configuration.parseRevisionFive input pinSlots
  fromValidated localConfig sealed crypto

def initial (config : S25.Config) : S25.NodeState :=
  S25.Node.initial config

end Node.S25Config
