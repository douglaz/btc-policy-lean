import Verifier.ArtifactSchema
import Verifier.DescriptorGrammar
import Verifier.EscapeWallet
import Verifier.ManifestIndependence
import Verifier.RecoverySequence
import Verifier.Seal
import Verifier.SocketAddress

namespace Verifier

inductive Artifact where
  | manifest | descriptor | walletId | manifestHash | coordinatorKey | walletPolicy | backupIndex
  deriving Repr

def Artifact.filename : Artifact → String
  | .manifest => "manifest.json"
  | .descriptor => "descriptor.txt"
  | .walletId => "wallet-id.txt"
  | .manifestHash => "manifest-hash.txt"
  | .coordinatorKey => "coordinator-auth.pubkey"
  | .walletPolicy => "wallet-policy.json"
  | .backupIndex => "backup-index.json"

/-- `MAN-33`: the most bytes each file may hold, a final newline included. -/
def Artifact.limit : Artifact → Nat
  | .manifest => 128 * 1024
  | .descriptor | .walletPolicy | .backupIndex => 16 * 1024
  | .walletId | .manifestHash | .coordinatorKey => 256

inductive ReadError where
  | missing | inaccessible | notRegular | oversized | invalidUtf8
  deriving Repr

inductive RevisionError where
  | missing | wrongType | invalidInteger | neverSealed1 | neverSealed2 | neverSealed3
  | unsupported (version : Int)
  deriving Repr

inductive TemplateError where
  | notWsh | notMiniscript | notOrI | normalBranch | recoveryBranch
  | heightLock | lockTooLarge | zeroLock | recoveryMultisig | keyNotCompressed
  | duplicateKey | thresholdTooSmall | wrongNodeCount | tooManyNodes | unorderedNodes
  deriving Repr

inductive Destination where
  | escape
  | hot (index : Nat)
  deriving Repr

inductive EndorsementError where
  | hexForm | length | der | highS | invalidScalar | verification | preimage | crypto
  deriving Repr

inductive IndexError where
  | json | members | policyUnlisted
  deriving Repr

inductive Refusal where
  | artifact (file : Artifact) (reason : ReadError)
  | json (reason : StrictJson.Error)
  | revision (reason : RevisionError)
  | schema (reason : ArtifactSchema.Error)
  | descriptor (reason : DescriptorGrammar.Error)
  | descriptorMismatch
  | template (reason : TemplateError)
  | walletIdMismatch
  | templateClaimsMismatch
  /-- Exactly bitcoin, signet and regtest are admitted. -/
  | network
  | destination (role : Destination) (reason : DescriptorGrammar.Error)
  | destinationFlavor (role : Destination) (expected actual : ExtendedKeyFlavor)
  | allowlistOrder
  | coordinatorPoint
  | coordinatorMismatch
  | coordinatorRole
  | nodeId (index : Nat)
  | nodeSigningKey (index : Nat)
  | nodeEndpoint (index : Nat)
  | nodeChannelPoint (index : Nat)
  | channelCoordinator (index : Nat)
  | channelRepeated (index : Nat)
  | policyRange (field : String)
  | independence (reason : ManifestIndependence.Error)
  /-- `MAN-51` on mainnet, in words that name each answer that is yes. -/
  | escapeWallet (reason : String)
  | walletPolicy (reason : WalletPolicy.Error)
  | backupIndex (reason : IndexError)
  | manifestWidths
  | manifestHashMismatch
  | endorsement (index : Nat) (reason : EndorsementError)
  | maxMsgBytesWidth
  deriving Repr

private def flavorName : ExtendedKeyFlavor → String
  | .xpub => "xpub"
  | .tpub => "tpub"

private def readReason : ReadError → String
  | .missing => "missing"
  | .inaccessible => "inaccessible"
  | .notRegular => "not-regular"
  | .oversized => "oversized"
  | .invalidUtf8 => "invalid-utf8"

private def jsonReason : StrictJson.Error → String
  | .syntax => "syntax"
  | .trailingData => "trailing-data"
  | .depth => "depth"
  | .duplicateMember => "duplicate-member"
  | .fraction => "fraction"
  | .exponent => "exponent"
  | .negativeZero => "negative-zero"
  | .unsafeInteger => "unsafe-integer"

private def templateReason : TemplateError → String
  | .notWsh => "not-wsh"
  | .notMiniscript => "not-miniscript"
  | .notOrI => "not-or-i"
  | .normalBranch => "normal-branch"
  | .recoveryBranch => "recovery-branch"
  | .heightLock => "height-lock"
  | .lockTooLarge => "lock-too-large"
  | .zeroLock => "zero-lock"
  | .recoveryMultisig => "recovery-multisig"
  | .keyNotCompressed => "key-not-compressed"
  | .duplicateKey => "duplicate-key"
  | .thresholdTooSmall => "threshold-too-small"
  | .wrongNodeCount => "wrong-node-count"
  | .tooManyNodes => "too-many-nodes"
  | .unorderedNodes => "unordered-nodes"

private def descriptorReason : DescriptorGrammar.Error → String
  | .unsupported => "unsupported"
  | .repeatedSeparators => "repeated-separators"
  | .badChecksum => "bad-checksum"
  | .indefinite => "indefinite"
  | .invalidPoint => "invalid-point"
  | .invalidExtendedKey => "invalid-extended-key"
  | .notCanonical => "not-canonical"
  | .tooDeep => "too-deep"
  | .wrongFlavor flavor => "wrong-flavor-" ++ flavorName flavor

private def revisionReason : RevisionError → String
  | .missing => "missing"
  | .wrongType => "wrong-type"
  | .invalidInteger => "invalid-integer"
  | .neverSealed1 => "1-never-sealed"
  | .neverSealed2 => "2-never-sealed"
  | .neverSealed3 => "3-never-sealed"
  | .unsupported _ => "unsupported"

private def schemaReason : ArtifactSchema.Error → String
  | .expectedObject => "expected-object"
  | .missingMember name => "missing-member:" ++ name
  | .unknownMember _ => "unknown-member"
  | .memberType name => "wrong-type:" ++ name

private def destinationName : Destination → String
  | .escape => "escape"
  | .hot index => s!"hot[{index}]"

private def endorsementReason : EndorsementError → String
  | .hexForm => "hex-form"
  | .length => "length"
  | .der => "der"
  | .highS => "high-s"
  | .invalidScalar => "invalid-scalar"
  | .verification => "verification"
  | .preimage => "preimage"
  | .crypto => "crypto"

private def indexReason : IndexError → String
  | .json => "json"
  | .members => "members"
  | .policyUnlisted => "wallet-policy-unlisted"

/-- Render a refusal for diagnostics. Key errors report the role and reason. -/
def Refusal.code : Refusal → String
  | .artifact file reason => s!"artifact:{file.filename}:{readReason reason}"
  | .json reason => "json:" ++ jsonReason reason
  | .revision reason => "revision:" ++ revisionReason reason
  | .schema reason => "schema:" ++ schemaReason reason
  | .descriptor reason => "descriptor:" ++ descriptorReason reason
  | .template reason => "template:" ++ templateReason reason
  | .network => "network:expected-bitcoin-signet-regtest"
  | .destination role reason => s!"destination:{destinationName role}:{descriptorReason reason}"
  | .destinationFlavor role expected actual =>
    s!"destination:{destinationName role}:expected-{flavorName expected}:got-{flavorName actual}"
  | .nodeId index => s!"node-id:{index}"
  | .nodeSigningKey index => s!"node-signing-key:{index}"
  | .nodeEndpoint index => s!"node-endpoint:{index}"
  | .nodeChannelPoint index => s!"node-channel-point:{index}"
  | .channelCoordinator index => s!"channel-coordinator:{index}"
  | .channelRepeated index => s!"channel-repeated:{index}"
  | .descriptorMismatch => "descriptor-mismatch"
  | .walletIdMismatch => "wallet-id-mismatch"
  | .templateClaimsMismatch => "template-claims-mismatch"
  | .allowlistOrder => "allowlist-order"
  | .coordinatorPoint => "coordinator-point"
  | .coordinatorMismatch => "coordinator-mismatch"
  | .coordinatorRole => "coordinator-role-collision"
  | .policyRange field => "policy-range:" ++ field
  | .independence reason => "independence:" ++ match reason with
    | .descriptor => "descriptor"
    | .unranged => "unranged-cosigner"
    | .fingerprint => "fingerprint"
    | .derivation => "derivation"
    | .intersection => "key-intersection"
  | .escapeWallet reason => "escape-wallet: " ++ reason
  | .walletPolicy reason => "wallet-policy:" ++ reason.code
  | .backupIndex reason => "backup-index:" ++ indexReason reason
  | .manifestWidths => "manifest-widths"
  | .manifestHashMismatch => "manifest-hash-mismatch"
  | .endorsement index reason => s!"endorsement:{endorsementReason reason}:{index}"
  | .maxMsgBytesWidth => "max-msg-bytes-width"

instance : ToString Refusal := ⟨Refusal.code⟩

structure VaultTemplate where
  descriptor : String
  userKey : String
  threshold : Nat
  nodeKeys : List String
  recoveryTimelock : Nat
  recoveryKeys : List String
  deriving Repr

/-- The public values retained by OPR-15 after successful verification. -/
structure LiveVault where
  walletId : ByteArray
  manifestHash : ByteArray
  template : VaultTemplate
  allowlist : Array String
  escapeDescriptor : String
  maxDerivationIndex : Nat
  hotMaxPerTx : Nat
  hotMaxPerWindow : Nat
  hotWindowSecs : Nat
  network : String
  escapeFeerateFloor : Nat
  escapeCoveragePct : Nat
  maxMsgBytes : USize
  policyVersion : Nat
  refreshMinIntervalSecs : Nat
  refreshMaxFeerate : Nat
  coordinatorAuthPubkey : String
  pinnedEndpoints : Array (Array String)
  protocolVersion : Nat := 5

/-- A file's bytes, or none when it holds more than `limit`. It never reads further than that. -/
def readAtMost (path : System.FilePath) (limit : Nat) : IO (Option ByteArray) := do
  let handle ← IO.FS.Handle.mk path .read
  let bytes ← handle.read (limit + 1).toUSize
  return if bytes.size > limit then none else some bytes

private def artifactIO (file : Artifact) (action : IO α) : ExceptT Refusal IO α := do
  match ← action.toBaseIO with
  | .ok value => return value
  | .error (.noFileOrDirectory ..) => throw (.artifact file .missing)
  | .error _ => throw (.artifact file .inaccessible)

private def readText (directory : System.FilePath) (file : Artifact) (trim := true) : ExceptT Refusal IO String := do
  let path := directory / file.filename
  let metadata ← artifactIO file path.metadata
  unless metadata.type == .file do throw (.artifact file .notRegular)
  if metadata.byteSize.toNat > file.limit then throw (.artifact file .oversized)
  let some bytes ← artifactIO file (readAtMost path file.limit) | throw (.artifact file .oversized)
  let some contents := String.fromUTF8? bytes | throw (.artifact file .invalidUtf8)
  unless trim do return contents
  let asciiWhitespace (c : Char) := c.isWhitespace || c.toNat == 11 || c.toNat == 12
  return (contents.toSlice.dropWhile asciiWhitespace |>.dropEndWhile asciiWhitespace).toString

private def requireRevision (version : Int) (expected : Nat) : Except Refusal Unit := do
  if version == Int.ofNat expected then return ()
  throw (.revision (match version with
    | 1 => .neverSealed1
    | 2 => .neverSealed2
    | 3 => .neverSealed3
    | _ => .unsupported version))

private def checkRevision (text : String) : Except Refusal Unit := do
  let envelope ← (StrictJson.envelope text).mapError Refusal.json
  let .object members := envelope | throw (.revision .missing)
  let some (_, value) := members[0]? | throw (.revision .missing)
  let .number spelling := value | throw (.revision .wrongType)
  if spelling.contains '.' || spelling.contains 'e' || spelling.contains 'E' then
    throw (.revision .wrongType)
  let .ok version := StrictJson.integer spelling | throw (.revision .invalidInteger)
  requireRevision version Encoding.wireRevision

/-- `cold` is the reader Recovery keeps (`OPR-12`, `ADR-0030` decision 5): a set sealed before the
    integer bound of `WIR-1`, the nesting limit of `MAN-39` and the refusal of a repeated channel key
    stays recoverable. Assembly, seal, offline verification, startup and every live command read with
    all three. -/
def decodeManifest (text : String) (phase : ArtifactSchema.Phase) (cold := false) :
    Except Refusal ArtifactSchema.Manifest := do
  let value ← (if cold then StrictJson.parseCold text else StrictJson.parse text).mapError Refusal.json
  (ArtifactSchema.decode value phase (if cold then 2^64 - 1 else StrictJson.maxInteger)).mapError Refusal.schema

private def checkDescriptor (text expected : String) : Except Refusal DescriptorGrammar.Parsed := do
  let parsed ← (DescriptorGrammar.parse text).mapError Refusal.descriptor
  (DescriptorGrammar.checkDefinite parsed).mapError Refusal.descriptor
  unless parsed.canonical == expected do throw .descriptorMismatch
  return parsed

private def checkTemplate (parsed : DescriptorGrammar.Parsed) :
    Except Refusal VaultTemplate := do
  let .wsh script := parsed.output | throw (.template .notWsh)
  if let .sortedmulti .. := script then throw (.template .notMiniscript)
  let .orI normal recovery := script | throw (.template .notOrI)
  let .andV (.verify (.pk user)) (.multi threshold nodes) := normal |
    throw (.template .normalBranch)
  let .andV (.verify (.older lock)) (.multi recoveryThreshold recoveryKeys) := recovery |
    throw (.template .recoveryBranch)
  if lock &&& (2^22) == 0 then throw (.template .heightLock)
  if lock > 0x40ffff then throw (.template .lockTooLarge)
  if !RecoverySequence.valid lock then throw (.template .zeroLock)
  unless recoveryThreshold == 2 && recoveryKeys.length == 3 do throw (.template .recoveryMultisig)
  let keys := user :: nodes ++ recoveryKeys
  if keys.any (fun key => key.hasOrigin || key.isExtended) then throw (.template .keyNotCompressed)
  let materials := keys.map (·.material)
  unless materials.eraseDups == materials do throw (.template .duplicateKey)
  if threshold < 2 then throw (.template .thresholdTooSmall)
  if nodes.length != 2 * threshold - 1 then throw (.template .wrongNodeCount)
  if nodes.length > 15 then throw (.template .tooManyNodes)
  let nodeKeys := nodes.map (·.material)
  unless nodeKeys == nodeKeys.mergeSort (· ≤ ·) do throw (.template .unorderedNodes)
  return { descriptor := parsed.canonical, userKey := user.material, threshold, nodeKeys,
           recoveryTimelock := lock, recoveryKeys := recoveryKeys.map (·.material) }

/-- `OPR-74`: the vault's template from its descriptor alone, which must be in its one canonical spelling. -/
def coldTemplate (descriptor : String) : Except Refusal VaultTemplate := do
  checkTemplate (← checkDescriptor descriptor descriptor)

private def checkWalletId (manifest : ArtifactSchema.Manifest) (sibling : String)
    (computed : ByteArray) : Except Refusal Unit := do
  let expected := hexEncode computed
  unless sibling == expected && manifest.walletId == expected do throw .walletIdMismatch

private def checkClaims (manifest : ArtifactSchema.Manifest) (template : VaultTemplate) :
    Except Refusal Unit := do
  let n := template.nodeKeys.length
  unless manifest.t == Int.ofNat template.threshold && manifest.n == Int.ofNat n &&
    manifest.recoveryTimelock == Int.ofNat template.recoveryTimelock && manifest.nodes.size == n do
    throw .templateClaimsMismatch

private def byteValues (value : ByteArray) : List Nat :=
  value.data.toList.map UInt8.toNat

private def utf8 (value : String) : List Nat :=
  byteValues value.toUTF8

/-- Byte-wise strict lexicographic order of rendered UTF-8 strings. -/
private def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLt as bs)

/-- `MAN-2`: the hot-only allowlist is sorted and deduplicated. -/
private def ascending : List (List Nat) → Bool
  | a :: b :: rest => lexLt a b && ascending (b :: rest)
  | _ => true

private def checkDestination (role : Destination) (text : String) (flavor : ExtendedKeyFlavor)
    (cold : Bool) : Except Refusal DescriptorGrammar.Output :=
  (DescriptorGrammar.checkDestination text flavor cold).mapError fun
    | .wrongFlavor actual => .destinationFlavor role flavor actual
    | reason => .destination role reason

/-- The network's number and the escape wallet's descriptor as it was read. -/
private def checkNetwork (manifest : ArtifactSchema.Manifest) (cold : Bool) :
    Except Refusal (Nat × DescriptorGrammar.Output) := do
  let (network, flavor) ← match manifest.network with
    | "bitcoin" => pure (1, ExtendedKeyFlavor.xpub)
    | "signet" => pure (2, ExtendedKeyFlavor.tpub)
    | "regtest" => pure (3, ExtendedKeyFlavor.tpub)
    | _ => throw .network
  let wallet ← checkDestination .escape manifest.escapeDescriptor flavor cold
  for (descriptor, index) in manifest.hotAllowlist.toList.zipIdx do
    discard <| checkDestination (.hot index) descriptor flavor cold
  let hot := manifest.hotAllowlist.toList.map utf8
  let escape := utf8 manifest.escapeDescriptor
  unless hot.all (· != escape) && ascending hot do throw .allowlistOrder
  return (network, wallet)

/-- `WIR-2`: the sibling is the key's lowercase hex text. -/
private def checkCoordinator (manifest : ArtifactSchema.Manifest) (sibling : String) :
    Except Refusal Unit := do
  let some key := DescriptorGrammar.compressedPoint sibling | throw .coordinatorPoint
  unless sibling == hexEncode key do throw .coordinatorPoint
  unless manifest.coordinatorAuthPubkey == sibling do throw .coordinatorMismatch

private def checkNodes (manifest : ArtifactSchema.Manifest) (template : VaultTemplate) :
    Except Refusal Unit := do
  for (index, key) in template.nodeKeys.zipIdx.map Prod.swap do
    let some node := manifest.nodes[index]? | throw .templateClaimsMismatch
    unless node.nodeId == Int.ofNat index do throw (.nodeId index)
    unless node.signingPubkey == key do throw (.nodeSigningKey index)
    unless !node.endpoints.isEmpty && node.endpoints.all (fun endpoint => (SocketAddress.form endpoint).isSome) do
      throw (.nodeEndpoint index)
    let some channel := DescriptorGrammar.compressedPoint node.channelPubkey |
      throw (.nodeChannelPoint index)
    unless node.channelPubkey == hexEncode channel do throw (.nodeChannelPoint index)

private def checkManifestHash (manifest : ArtifactSchema.Manifest) (sibling : String)
    (computed : ByteArray) : Except Refusal Unit := do
  let expected := hexEncode computed
  unless sibling == expected && manifest.manifestHash == expected do throw .manifestHashMismatch

private def endorsementFailure (index : Nat) : Secp.Error → Refusal
  | .signatureTooLong => .endorsement index .length
  | .notStrictDer => .endorsement index .der
  | .highS => .endorsement index .highS
  | .invalidScalar => .endorsement index .invalidScalar
  | .verifyFailed => .endorsement index .verification
  | _ => .endorsement index .crypto

private def retain (manifest : ArtifactSchema.Manifest) (template : VaultTemplate)
    (walletId manifestHash : ByteArray) : Except Refusal LiveVault := do
  let maxMsgBytes := manifest.maxMsgBytes.toNat.toUSize
  unless Int.ofNat maxMsgBytes.toNat == manifest.maxMsgBytes do throw .maxMsgBytesWidth
  return {
    walletId, manifestHash, template, maxMsgBytes
    allowlist := manifest.hotAllowlist.push manifest.escapeDescriptor
    escapeDescriptor := manifest.escapeDescriptor
    maxDerivationIndex := manifest.maxDerivationIndex.toNat
    hotMaxPerTx := manifest.hotMaxPerTx.toNat
    hotMaxPerWindow := manifest.hotMaxPerWindow.toNat
    hotWindowSecs := manifest.hotWindowSecs.toNat
    network := manifest.network
    escapeFeerateFloor := manifest.escapeFeerateFloor.toNat
    escapeCoveragePct := manifest.escapeCoveragePct.toNat
    policyVersion := manifest.policyVersion.toNat
    refreshMinIntervalSecs := manifest.refreshMinIntervalSecs.toNat
    refreshMaxFeerate := manifest.refreshMaxFeerate.toNat
    coordinatorAuthPubkey := manifest.coordinatorAuthPubkey
    pinnedEndpoints := manifest.nodes.map (·.endpoints)
    protocolVersion := manifest.protocolVersion.toNat
  }

structure Assembly where
  private mk ::
  template : VaultTemplate
  walletId : ByteArray
  manifestHash : ByteArray

/-- `WIR-1`: every sealed integer is at most 2^53 - 1, a guardian's TOML included. The values not
    listed here have a narrower width or equal a descriptor's. -/
private def boundedIntegers (m : ArtifactSchema.Manifest) : List (String × Bool) :=
  [("max_msg_bytes", m.maxMsgBytes), ("hot_max_per_tx", m.hotMaxPerTx),
   ("hot_max_per_window", m.hotMaxPerWindow), ("hot_window_secs", m.hotWindowSecs),
   ("escape_feerate_floor", m.escapeFeerateFloor),
   ("refresh_min_interval_secs", m.refreshMinIntervalSecs),
   ("refresh_max_feerate", m.refreshMaxFeerate)].map fun (field, value) =>
    (field, decide (value ≤ Int.ofNat StrictJson.maxInteger))

private def checkPublicRanges (m : ArtifactSchema.Manifest) (cold : Bool) : Except Refusal Unit := do
  let ranges : List (String × Bool) := [
    ("max_msg_bytes", m.maxMsgBytes ≥ 511),
    ("hot_max_per_tx", m.hotMaxPerTx > 0 && m.hotMaxPerTx ≤ m.hotMaxPerWindow),
    ("hot_window_secs", m.hotWindowSecs > 0),
    ("escape_coverage_pct", 51 ≤ m.escapeCoveragePct && m.escapeCoveragePct ≤ 100),
    ("escape_feerate_floor", m.escapeFeerateFloor ≥ 0 &&
      (m.escapeCoveragePct < 100 || m.escapeFeerateFloor == 0)),
    ("refresh_min_interval_secs", m.refreshMinIntervalSecs > 0),
    ("refresh_max_feerate", m.refreshMaxFeerate > 0)]
  for (field, valid) in (if cold then [] else boundedIntegers m) ++ ranges do
    unless valid do throw (.policyRange field)

/-- `NCH-4` derives each channel key from its node's own signing key, so no two members share one.
    A `cold` read leaves that check out: Recovery uses no channel key.
    Every endpoint has one form, loopback or routable. Host names are pinned as written.
    Literals use the same address comparison as the listener, including IPv4-mapped IPv6. -/
private def checkPublicMembers (m : ArtifactSchema.Manifest) (cold : Bool) : Except Refusal Unit := do
  let mut pinned := []
  let mut forms := []
  let mut channels := []
  for (entry, i) in m.nodes.toList.zipIdx do
    if entry.channelPubkey == m.coordinatorAuthPubkey then throw (.channelCoordinator i)
    if !cold && channels.contains entry.channelPubkey then throw (.channelRepeated i)
    channels := entry.channelPubkey :: channels
    if entry.endpoints.isEmpty then throw (.nodeEndpoint i)
    for endpoint in entry.endpoints do
      let some parsed := SocketAddress.parse endpoint | throw (.nodeEndpoint i)
      let some form := parsed.form | throw (.nodeEndpoint i)
      let address := (SocketAddress.literal parsed.host parsed.port).getD endpoint
      if pinned.contains address || forms.any (· != form) then throw (.nodeEndpoint i)
      pinned := address :: pinned
      forms := [form]

/-- The definite keys `MAN-28` compares with the escape wallet's, each with its role. -/
private def namedRoles (template : VaultTemplate) (coordinator : String) : List (String × String) :=
  let numbered := fun (role : String) (keys : List String) =>
    keys.zipIdx.map fun (key, index) => (s!"{role}[{index}]", key)
  ("user", template.userKey) :: ("coordinator", coordinator) ::
    numbered "node" template.nodeKeys ++ numbered "recovery" template.recoveryKeys

/-- Shared revision-5 public checks, with the local timing parameters absent from the input. -/
def validateAssembly (m : ArtifactSchema.Manifest) (descriptor wallet coordinator : String)
    (cold := false) : Except Refusal Assembly := do
  requireRevision m.protocolVersion Encoding.wireRevision
  let parsed ← checkDescriptor descriptor m.vaultDescriptor
  let template ← checkTemplate parsed
  let walletId := sha256 template.descriptor.toUTF8
  checkWalletId m wallet walletId
  checkClaims m template
  let (network, escape) ← checkNetwork m cold
  checkCoordinator m coordinator
  -- `MAN-10` names the user key and the node keys, `DOM-12` the recovery keys.
  if (template.userKey :: template.nodeKeys ++ template.recoveryKeys).contains coordinator then
    throw .coordinatorRole
  checkNodes m template
  checkPublicMembers m cold
  checkPublicRanges m cold
  let some manifestHash := Seal.digest m network | throw .manifestWidths
  let roles := namedRoles template coordinator
  (ManifestIndependence.check m.escapeDescriptor m.hotAllowlist roles m.maxDerivationIndex.toNat).mapError
    Refusal.independence
  -- Recovery from the cold keys does not depend on it (`OPR-12`).
  if !cold && m.network == "bitcoin" then
    if let some reason := EscapeWallet.refusal escape then throw (.escapeWallet reason)
  return ⟨template, walletId, manifestHash⟩

/-- `MAN-28`'s evidence for public values this validator accepted. `accounts` are the vault's keys under
    the option of `MAN-47`, in the descriptor's order. -/
private def independence (template : VaultTemplate) (coordinator escape : String) (hot : Array String)
    (maxIndex : Nat) (accounts : List WalletPolicy.Account) : Except Refusal ManifestIndependence.Report :=
  let roles := namedRoles template coordinator
  let owners := (roles.map (·.1)).filter (· != "coordinator")
  (ManifestIndependence.report escape hot roles maxIndex (owners.zip accounts)).mapError Refusal.independence

def Assembly.independence (checked : Assembly) (m : ArtifactSchema.Manifest)
    (accounts : List WalletPolicy.Account := []) : Except Refusal ManifestIndependence.Report :=
  Verifier.independence checked.template m.coordinatorAuthPubkey m.escapeDescriptor m.hotAllowlist
    m.maxDerivationIndex.toNat accounts

def VaultTemplate.shape (template : VaultTemplate) : WalletPolicy.Shape :=
  { threshold := template.threshold, timelock := template.recoveryTimelock, user := template.userKey
    nodes := template.nodeKeys, recovery := template.recoveryKeys }

/-- `MAN-48`'s check of a wallet policy file against the descriptor it belongs to. -/
def VaultTemplate.accounts (template : VaultTemplate) (network text : String) :
    Except Refusal (List WalletPolicy.Account) :=
  (WalletPolicy.check (WalletPolicy.flavor network) template.shape text).mapError Refusal.walletPolicy

/-- That check, and `MAN-28`'s comparisons for the option. -/
def LiveVault.checkPolicy (vault : LiveVault) (text : String) : Except Refusal (List WalletPolicy.Account) := do
  let accounts ← vault.template.accounts vault.network text
  -- The allowlist ends with the escape descriptor.
  discard <| independence vault.template vault.coordinatorAuthPubkey vault.escapeDescriptor vault.allowlist.pop
    vault.maxDerivationIndex accounts
  return accounts

/-- Round two, offline verification and startup verify the same recomputed seal. -/
def validateEndorsed (m : ArtifactSchema.Manifest) (descriptor wallet coordinator hash : String)
    (cold := false) : Except Refusal LiveVault := do
  let checked ← validateAssembly m descriptor wallet coordinator cold
  checkManifestHash m hash checked.manifestHash
  for (entry, i) in m.nodes.toList.zipIdx do
    let hex := entry.channelEndorsement
    unless hex.utf8ByteSize ≤ 144 && hex.utf8ByteSize % 2 == 0 do throw (.endorsement i .length)
    let some signature := hexDecode hex | throw (.endorsement i .hexForm)
    unless hexEncode signature == hex do throw (.endorsement i .hexForm)
    (Secp.checkSignature signature).mapError (endorsementFailure i)
    let some key := hexDecode entry.signingPubkey | throw (.endorsement i .crypto)
    let some digest := Seal.endorsement checked.walletId checked.manifestHash entry |
      throw (.endorsement i .preimage)
    (Secp.verify key signature digest).mapError (endorsementFailure i)
  retain m checked.template checked.walletId checked.manifestHash

private def fromCheck (result : Except Refusal α) : ExceptT Refusal IO α :=
  ExceptT.mk (pure result)

def readAssembly (text : String) (cold := false) : Except Refusal Assembly := do
  checkRevision text
  let manifest ← decodeManifest text .assembly
  let checked ← validateAssembly manifest manifest.vaultDescriptor manifest.walletId manifest.coordinatorAuthPubkey cold
  if !manifest.manifestHash.isEmpty then checkManifestHash manifest manifest.manifestHash checked.manifestHash
  return checked

/-- Read the five named files and construct the live vault after the shared endorsed checks. -/
private def readRevisionFive (directory : System.FilePath) (text : String) (cold : Bool) : IO (Except Refusal LiveVault) :=
  (do
    fromCheck (checkRevision text)
    let manifest ← fromCheck (decodeManifest text .endorsed cold)
    let descriptor ← readText directory .descriptor
    let wallet ← readText directory .walletId
    let coordinator ← readText directory .coordinatorKey
    let hash ← readText directory .manifestHash
    fromCheck (validateEndorsed manifest descriptor wallet coordinator hash cold) :
      ExceptT Refusal IO LiveVault).run

def readArtifacts (directory : System.FilePath) (cold := false) : IO (Except Refusal LiveVault) := do
  -- `WIR-1`: only the JSON parser decides which whitespace is accepted in a current manifest.
  match ← (readText directory .manifest (trim := cold)).run with
  | .error refusal => return .error refusal
  | .ok text =>
    readRevisionFive directory text cold

/-- Whether the folder has an entry of this name, a broken link included. -/
def Artifact.present (directory : System.FilePath) (file : Artifact) : BaseIO Bool :=
  return !((← (directory / file.filename).symlinkMetadata.toBaseIO) matches .error (.noFileOrDirectory ..))

/-- Whether the text of `backup-index.json` names the wallet policy file. `files` maps names to strings
    (`MAN-33`); its other names and what the strings say are for `backup verify`. -/
def indexNamesPolicy (text : String) : Except IndexError Bool := do
  let .ok (.object members) := StrictJson.parse text | throw .json
  let some (_, .object files) := members.find? (·.1 == "files") | throw .members
  unless files.all (·.2 matches .string _) do throw .members
  return files.any (·.1 == Artifact.walletPolicy.filename)

/-- Offline verification: the shared checks, then the wallet policy file if the set has one. The index names
    that file exactly when the set has it (`CNF-187`), and a folder without an index names nothing. No other
    reader takes a fault of either for a fault of the set. -/
def verifyArtifacts (directory : System.FilePath) : IO (Except Refusal LiveVault) :=
  (do
    let vault ← ExceptT.mk (readArtifacts directory)
    let named ← if ← Artifact.backupIndex.present directory then
        fromCheck ((indexNamesPolicy (← readText directory .backupIndex (trim := false))).mapError .backupIndex)
      else pure false
    unless named do
      if ← Artifact.walletPolicy.present directory then throw (.backupIndex .policyUnlisted)
      return vault
    discard <| fromCheck (vault.checkPolicy (← readText directory .walletPolicy (trim := false)))
    return vault : ExceptT Refusal IO LiveVault).run

end Verifier
