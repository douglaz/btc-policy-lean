import Node.Argon2
import Node.Budget
import Node.Request
import Node.TaggedHash
import Node.Toml
import Node.Http
import Verifier.DescriptorGrammar
import Verifier.Reader
import Verifier.SHA256
import Verifier.SocketAddress
import S25Core.Figures

namespace Node.Configuration

open Verifier

inductive Error where
  | syntax
  | duplicate
  | unknownTable
  | unknownTopKey
  | unknownTableKey
  | missing
  | type
  | version
  | network
  | coordinatorKey
  | descriptorSyntax
  | descriptorWsh
  | descriptorMiniscript
  | descriptorOr
  | descriptorNormal
  | descriptorRecovery
  | recoveryHeight
  | recoveryWidth
  | recoveryMultisig
  | descriptorKey
  | descriptorDuplicate
  | threshold
  | federationSize
  | federationLimit
  | descriptorOrder
  | holdAge
  | windowAge
  | zeroTxCap
  | zeroWindowCap
  | hotCaps
  | combineSlack
  | refreshInterval
  | refreshFee
  | epsilonAge
  | duressAge
  | deliveryZero
  | deliveryAge
  | coverage
  | completeCoverage
  | holdSlack
  | escapeAbsent
  | escapeDescriptor
  | allowDescriptor
  | escapeMainFlavor
  | escapeTestFlavor
  | allowMainFlavor
  | allowTestFlavor
  | equalSalts
  | attempts
  | attemptWindow
  | attemptBackoff
  | attemptLockout
  | backendMissing
  | backendAddress
  | backendAuth
  | coordinatorUser
  | coordinatorNode
  | coordinatorLocalChannel
  | channelMissing
  | concurrency
  | sendDeadline
  | listenPort
  | nodeCount
  | nodeOrder
  | nodeSigning
  | nodeChannelKey
  | nodeChannelCoordinator
  | endpointEmpty
  | endpointSyntax
  | endpointLoopback
  | endpointShared
  | ownId
  | ownSigning
  | manifestExpected
  | manifestMismatch
  | endorsement
  | ownChannel
  | ownEndpoint
  | ownFirstEndpoint
  | configRead
  | durableStorage
  | hardening
  | keyLock
  | keyPublic
  | channelDerivation
  | signingMembership
  | random
  | sharedManifest (reason : String)
  | operatorEndpoint
  | operatorCredential
  | operatorHorizon
  | operatorTlsKey
  | listenAddr
  | readAuth
  | readAuthReuse
  | routableOnly
  | tlsIdentity
  | mainnetPilot
  | bundleFile
  | pinInput
  | retiredKey (name : String)
  | ceremonyFolder
  | ceremonySocket
  | guardianUnreachable
  | ceremonyRequest
  | templateSecret
  | oversized
  | duressZero
  | operatorMainnet
  | unendorsed
  | mainnetOverride
  deriving Repr, BEq

def Error.diagnostic : Error → UInt32 × String
  | .syntax => (10, "invalid TOML configuration")
  | .duplicate => (11, "duplicate TOML key or table")
  | .unknownTable => (12, "unknown TOML table")
  | .unknownTopKey => (13, "unknown top-level configuration key")
  | .unknownTableKey => (14, "unknown configuration table key")
  | .missing => (15, "missing required configuration key")
  | .type => (16, "wrong configuration value type or integer width")
  | .version => (17, "unsupported protocol version (expected 5)")
  | .network => (18, "allowed networks are bitcoin, signet and regtest")
  | .coordinatorKey => (23, "invalid compressed coordinator public key")
  | .descriptorSyntax => (24, "invalid vault descriptor")
  | .descriptorWsh => (25, "vault descriptor must be wsh")
  | .descriptorMiniscript => (26, "vault descriptor must contain raw miniscript")
  | .descriptorOr => (27, "vault descriptor must use or_i")
  | .descriptorNormal => (28, "invalid normal branch")
  | .descriptorRecovery => (29, "invalid recovery branch")
  | .recoveryHeight => (30, "recovery timelock must be time-based")
  | .recoveryWidth => (31, "recovery timelock exceeds its field width")
  | .recoveryMultisig => (32, "recovery must be 2-of-3")
  | .descriptorKey => (33, "invalid definite compressed vault key")
  | .descriptorDuplicate => (34, "duplicate vault key")
  | .threshold => (35, "normal threshold must be at least two")
  | .federationSize => (36, "normal federation size must be twice the threshold minus one")
  | .federationLimit => (37, "normal federation exceeds 15 nodes")
  | .descriptorOrder => (38, "vault node keys must be in canonical order")
  | .holdAge => (39, "hold must be shorter than maximum commitment age")
  | .windowAge => (40, "hot window must cover maximum commitment age")
  | .zeroTxCap => (41, "hot transaction cap must be positive")
  | .zeroWindowCap => (42, "hot window cap must be positive")
  | .hotCaps => (43, "hot transaction cap exceeds hot window cap")
  | .combineSlack => (44, "combine slack must be at least 20 seconds")
  | .refreshInterval => (45, "refresh interval must be positive")
  | .refreshFee => (46, "refresh feerate cap must be positive")
  | .epsilonAge => (47, "epsilon exceeds maximum commitment age")
  | .duressAge => (48, "duress delay exceeds maximum commitment age")
  | .deliveryZero => (49, "delivery horizon must be positive")
  | .deliveryAge => (50, "delivery horizon must be shorter than maximum commitment age")
  | .coverage => (51, "escape coverage must be 51 to 100 percent")
  | .completeCoverage => (52, "100 percent escape coverage requires a zero feerate floor")
  | .holdSlack => (53, "hold and combine slack exceed maximum commitment age")
  | .escapeAbsent => (54, "escape descriptor is absent from the allowlist")
  | .escapeDescriptor => (55, "invalid escape destination descriptor")
  | .allowDescriptor => (56, "invalid allowlist destination descriptor")
  | .escapeMainFlavor => (57, "escape descriptor requires xpub, found tpub")
  | .escapeTestFlavor => (58, "escape descriptor requires tpub, found xpub")
  | .allowMainFlavor => (59, "allowlist descriptor requires xpub, found tpub")
  | .allowTestFlavor => (60, "allowlist descriptor requires tpub, found xpub")
  | .equalSalts => (69, "the two PIN slot salts are equal")
  | .attempts => (70, "PIN attempt limit must be 1 to 1024")
  | .attemptWindow => (71, "PIN attempt window must be positive")
  | .attemptBackoff => (72, "PIN attempt backoff schedule must be nonempty")
  | .attemptLockout => (73, "PIN attempt lockout must be positive")
  | .backendMissing => (74, "channel configuration requires a chain backend")
  | .backendAddress => (75, "invalid chain backend RPC socket address")
  | .backendAuth => (76, "chain backend auth must encode user:password in base64")
  | .coordinatorUser => (77, "coordinator public key equals user public key")
  | .coordinatorNode => (78, "coordinator public key equals a node signing public key")
  | .coordinatorLocalChannel => (79, "coordinator public key equals local channel public key")
  | .channelMissing => (80, "channel configuration is required to reach the serving point")
  | .concurrency => (81, "channel concurrency bound is unrepresentable")
  | .sendDeadline => (82, "channel send deadline must be positive")
  | .listenPort => (83, "listen port must be nonzero")
  | .nodeCount => (84, "channel node count differs from the descriptor")
  | .nodeOrder => (85, "channel node ids must be contiguous in canonical order")
  | .nodeSigning => (86, "channel node signing key differs from the descriptor")
  | .nodeChannelKey => (87, "invalid channel node public key")
  | .nodeChannelCoordinator => (88, "channel node public key equals coordinator public key")
  | .endpointEmpty => (89, "channel node must have at least one endpoint")
  | .endpointSyntax => (90, "channel endpoint is not a canonical socket address")
  | .endpointLoopback => (91, "channel endpoints must all be 127.0.0.1 or all routable hosts")
  | .endpointShared => (92, "channel endpoint is shared by different nodes")
  | .ownId => (93, "local channel node id is out of range")
  | .ownSigning => (94, "local channel node id names a different signing key")
  | .manifestExpected => (95, "expected manifest hash must be 32 bytes of hex")
  | .manifestMismatch => (96, "WRONG_MANIFEST")
  | .endorsement => (97, "invalid channel endorsement")
  | .ownChannel => (98, "derived local channel public key differs from the manifest")
  | .ownEndpoint => (99, "local endpoints omit the listen port")
  | .ownFirstEndpoint => (100, "first local endpoint does not match the listen port")
  | .configRead => (101, "configuration file open or read failed")
  | .durableStorage => (102, "configuration filesystem must be tmpfs or ramfs")
  | .hardening => (103, "process hardening failed")
  | .keyLock => (110, "allocating or locking a key failed")
  | .keyPublic => (111, "public key derivation failed")
  | .channelDerivation => (112, "channel key derivation failed")
  | .signingMembership => (113, "guardian signing public key is absent from the vault descriptor")
  | .random => (114, "carrier salt generation failed")
  | .sharedManifest reason => (115, "sealed public manifest refused: " ++ reason)
  | .operatorEndpoint => (116, "escape operator endpoint must be 127.0.0.1 or a routable host, with a nonzero port")
  | .operatorCredential => (117, "escape operator credential_hex must be 64 lowercase hex characters")
  | .operatorHorizon => (118, "escape operator needs a delivery horizon below the combine slack")
  | .operatorTlsKey => (119, "escape operator tls_pubkey_hex is 64 lowercase hex characters, required off loopback only")
  | .listenAddr => (125, "listen_addr must be 0.0.0.0, [::] or a routable IP literal, with the listen port")
  | .readAuth => (126, "read_auth bearer_hex must be 64 lowercase hex characters")
  | .readAuthReuse => (127, "read credential repeats a key, a PIN, a PIN digest or another credential")
  | .routableOnly => (128, "listen_addr and read_auth need routable endpoints")
  | .tlsIdentity => (129, "TLS identity could not be created")
  | .mainnetPilot => (135, "network bitcoin needs the explicit pilot setting --pilot-mainnet")
  | .bundleFile => (136, "ceremony bundle file cannot be written")
  | .pinInput => (137, "the ceremony needs two different PIN lines of 1 to 63 bytes")
  | .retiredKey name =>
    (138, s!"configuration holds the retired key {name}: the guardian keeps its keys and PIN slots in memory")
  | .ceremonyFolder => (139, "ceremony folder must be an owner-only (0700) directory")
  | .ceremonySocket => (140, "ceremony socket could not be opened")
  | .guardianUnreachable => (141, "no running guardian answered on the ceremony socket")
  | .ceremonyRequest => (142, "malformed ceremony request")
  | .templateSecret => (144, "the endorsement template holds a credential: it must be the public unsigned template")
  | .oversized => (145, "a configuration or template holds at most 262144 bytes")
  | .duressZero => (146, "duress delay must be at least one second")
  | .operatorMainnet => (147, "escape operator is for test networks only")
  | .unendorsed =>
    (148, "a timing value or the PIN attempt budget differs from the template this guardian endorsed last")
  | .mainnetOverride =>
    (149, "network bitcoin takes no guardian whose ceremony had a test override: " ++
      "a weak PIN digest cost or durable storage")

private def check (test : Bool) (reason : Error) : Except Error Unit :=
  unless test do throw reason

private def require (value : Option α) (reason : Error) : Except Error α :=
  match value with
  | some value => .ok value
  | none => .error reason

private def entry (table : Toml.Table) (key : String) : Option Toml.Value :=
  table.findSome? fun (name, value) => if key == name then some value else none

private def fields (table : Toml.Table) (keys : List String) (reason := Error.unknownTableKey) :
    Except Error Unit :=
  check (table.all (fun (key, _) => key ∈ keys)) reason

private def stringValue : Toml.Value → Except Error String
  | .text value => pure value
  | _ => throw .type

private def integerValue (exclusiveMax : Option Nat) : Toml.Value → Except Error Nat
  | .number value => do
    check (value ≥ 0 && exclusiveMax.all (value.toNat < ·)) .type
    pure value.toNat
  | _ => throw .type

private def field (decode : Toml.Value → Except Error α) (table : Toml.Table) (key : String)
    (default : Option α := none) : Except Error α :=
  match entry table key with
  | some value => decode value
  | none => require default .missing

private def str (table : Toml.Table) (key : String) : Except Error String :=
  field stringValue table key

private def uint (bits : Nat) (table : Toml.Table) (key : String)
    (default : Option Nat := none) : Except Error Nat :=
  field (integerValue (some (2 ^ bits))) table key default

/-- The sealed fields a configuration may leave out (`MAN-7`, `MAN-8`). The local parse and the
    stated manifest both read them here, so an omitted field is sealed at its default. -/
private inductive SealedDefault
  | refreshInterval | refreshMaxFeerate | escapeCoverage | escapeFloor | maxMsgBytes

private def sealedUint (table : Toml.Table) : SealedDefault → Except Error Nat
  | .refreshInterval => uint 64 table "refresh_min_interval_secs" (some 2592000)
  | .refreshMaxFeerate => uint 64 table "refresh_max_feerate" (some 100)
  | .escapeCoverage => uint 8 table "escape_coverage_pct" (some 95)
  | .escapeFloor => uint 64 table "escape_feerate_floor" (some 1)
  | .maxMsgBytes => uint 64 table "max_msg_bytes" (some 1048576)

private def listValue (decode : Toml.Value → Except Error α) :
    Toml.Value → Except Error (List α)
  | .array values => values.mapM decode
  | _ => throw .type

private def bytes (text : String) (size : Nat) (reason : Error) : Except Error ByteArray := do
  check (text.utf8ByteSize == 2 * size) reason
  require (hexDecode text) reason

/-- Exactly `size` bytes of lowercase hex. -/
private def lowerHex (text : String) (size : Nat) (reason : Error) : Except Error ByteArray := do
  check (text.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) reason
  bytes text size reason

private def byteValues (bytes : ByteArray) : List Nat := bytes.data.toList.map UInt8.toNat
private def utf8 (text : String) : List Nat := byteValues text.toUTF8

inductive Network where
  | bitcoin | signet | regtest
  deriving BEq

def Network.code : Network → Nat
  | .bitcoin => 1
  | .signet => 2
  | .regtest => 3

private def Network.flavor : Network → ExtendedKeyFlavor
  | .bitcoin => .xpub
  | _ => .tpub

def readNetwork : String → Except Error Network
  | "bitcoin" => pure .bitcoin
  | "signet" => pure .signet
  | "regtest" => pure .regtest
  | _ => throw .network

structure Vault where
  descriptor : DescriptorGrammar.Parsed
  walletId : ByteArray
  user : ByteArray
  signingKeys : List ByteArray
  threshold : Nat

private def vault (text : String) : Except Error Vault := do
  let parsed ← (DescriptorGrammar.parse text).mapError (fun _ => .descriptorSyntax)
  let .wsh script := parsed.output | throw .descriptorWsh
  if let .sortedmulti .. := script then throw .descriptorMiniscript
  let .orI normal recovery := script | throw .descriptorOr
  let .andV (.verify (.pk user)) (.multi threshold nodes) := normal | throw .descriptorNormal
  let .andV (.verify (.older lock)) (.multi recoverT recoverKeys) := recovery |
    throw .descriptorRecovery
  check (lock &&& (2^22) != 0) .recoveryHeight
  check (lock ≤ 0x40ffff) .recoveryWidth
  check (recoverT == 2 && recoverKeys.length == 3) .recoveryMultisig
  let toPoint (key : DescriptorGrammar.Key) : Except Error ByteArray := do
    check (!key.hasPath && !key.hasOrigin && !key.isExtended) .descriptorKey
    require (DescriptorGrammar.compressedPoint key.material) .descriptorKey
  let user ← toPoint user
  let signingKeys ← nodes.mapM toPoint
  let recoverKeys ← recoverKeys.mapM toPoint
  let keys := user :: signingKeys ++ recoverKeys
  check (keys.eraseDups == keys) .descriptorDuplicate
  check (threshold ≥ 2) .threshold
  check (signingKeys.length == 2 * threshold - 1) .federationSize
  check (signingKeys.length ≤ 15) .federationLimit
  let spellings := nodes.map (·.material)
  check (spellings == spellings.mergeSort (· ≤ ·)) .descriptorOrder
  return { descriptor := parsed, walletId := sha256 parsed.canonical.toUTF8, user, signingKeys, threshold }

/-- One enrolled PIN: its Argon2id cost and its place in the guardian's locked slot store, which
    holds its salt, its verifier and its role mask (`MAN-21`). Nothing in a slot names its role:
    the mask hides the role under a byte that only this PIN's own Argon2id output yields, and the
    Argon2id output itself is never stored. -/
structure PinSlot where
  params : Argon2.Params
  store : Secret.SlotStore
  index : UInt8

/-- The two enrolled PINs in the order the ceremony drew. The order carries no meaning. -/
structure PinSlots where
  first : PinSlot
  second : PinSlot

def PinSlots.list (slots : PinSlots) : List PinSlot := [slots.first, slots.second]

/-- Two slots in a new locked store, from salts, verifiers and masks the caller holds and then
    wipes. The configuration suites build their slots this way; a guardian enrolls its own. -/
def PinSlots.load (first second : Argon2.Params × ByteArray × ByteArray × UInt8) : IO PinSlots := do
  let some store ← Secret.createSlots | throw (IO.userError "PIN slot store could not be locked")
  let put := fun (index : UInt8) (slot : Argon2.Params × ByteArray × ByteArray × UInt8) => do
    let (params, salt, verifier, mask) := slot
    unless ← Secret.putSlot store index salt verifier mask do
      throw (IO.userError "a PIN slot needs a 16-byte salt and a 32-byte verifier")
    return ({ params, store, index } : PinSlot)
  return ⟨← put 0 first, ← put 1 second⟩

/-- What one slot says about a candidate PIN. Both fields are computed for every slot. -/
structure SlotReading where
  /-- `0xff` when the candidate gives the slot's verifier, otherwise 0. -/
  matched : UInt8
  /-- The slot's role byte unmasked with the candidate: 0 or 1 under the enrolled PIN. -/
  role : UInt8

/-- Scope the joined input `salt ‖ output` shared by the two PIN hashes. -/
def PinSlot.withHashInput (salt output : @& ByteArray) (use : ByteArray → IO α) : IO α :=
  let size := salt.size
  let joined := salt.copySlice 0 (Secret.buffer (size + output.size)) 0 size
  Secret.withBytes (output.copySlice 0 joined size output.size) use

/-- One Argon2id evaluation under a scoped copy of the slot's salt, then two tagged hashes of
    `salt ‖ output`: the locked store compares one with the verifier and unmasks the role with
    the other. Both run whatever the comparison says. The salt copy, the Argon2id output, the
    joined hash input and both digests are wiped on every path. -/
def PinSlot.read (slot : PinSlot) (pin : @& ByteArray)
    (phase : String → IO Unit := fun _ => pure ()) : IO SlotReading := do
  Secret.withBytes (← Secret.slotSalt slot.store slot.index) fun salt =>
    Argon2.withDigest slot.params pin salt ByteArray.empty ByteArray.empty
      (fun output => PinSlot.withHashInput salt output fun message =>
        TaggedHash.withTaggedHash "btc-policy/pin-verifier/v0" message fun verifier =>
          TaggedHash.withTaggedHash "btc-policy/pin-role/v0" message fun roleDigest => do
            let reading ← Secret.readSlot slot.store slot.index verifier roleDigest
            return { matched := (reading >>> 8).toUInt8, role := reading.toUInt8 })
      phase

inductive PinClass where
  | invalid | normal | duress

/-- Reads both slots in their order, whatever the first one says (`SPN-16`). An empty PIN is
    invalid after both readings, and so is a PIN that matches neither slot. A PIN that matches
    both fails closed to Duress. Otherwise the matching slot's unmasked role decides: 0 is
    Normal, 1 is Duress and any other value is invalid. The verdict is selected from the two
    folded masks without a branch on which slot matched. -/
def PinSlots.classify (slots : PinSlots) (pin : @& ByteArray)
    (phase : String → IO Unit := fun _ => pure ()) : IO PinClass := do
  let mut any : UInt8 := 0
  let mut both : UInt8 := 0xff
  let mut role : UInt8 := 0
  for slot in slots.list do
    let reading ← slot.read pin phase
    any := any ||| reading.matched
    both := both &&& reading.matched
    role := role ||| (reading.role &&& reading.matched)
  -- 0 wrong, 1 normal, 2 duress: a double match forces 2, a role outside {0, 1} forces 0.
  let single := (role.toUInt16 + 1).toUInt8 &&& ((((role >>> 1).toUInt16 - 1) >>> 8).toUInt8)
  let verdict := ((single &&& ~~~both) ||| (2 &&& both)) &&& any
  if pin.isEmpty then return .invalid
  return match verdict with
    | 1 => .normal
    | 2 => .duress
    | _ => .invalid

/-- The Carrier cost is symmetric in the two slots, so it does not depend on their order. -/
def carrierParams (slots : PinSlots) : Argon2.Params := {
  version := max slots.first.params.version slots.second.params.version
  passes := max slots.first.params.passes slots.second.params.passes
  memoryKiB := max slots.first.params.memoryKiB slots.second.params.memoryKiB
  lanes := max slots.first.params.lanes slots.second.params.lanes
  outputBytes := 32
}

private def attemptBudget (table : Toml.Table) : Except Error Budget.Config := do
  fields table ["max_attempts", "window_secs", "backoff_schedule", "lockout_secs"]
  let defaults : Budget.Config := {}
  let maxAttempts ← uint 64 table "max_attempts" (some defaults.maxAttempts)
  let window ← uint 64 table "window_secs" (some defaults.window)
  let backoff ← field (listValue (integerValue (some (2 ^ 64)))) table "backoff_schedule"
    (some defaults.backoff)
  let lockout ← uint 64 table "lockout_secs" (some defaults.lockout)
  check (maxAttempts ≥ 1 && maxAttempts ≤ 1024) .attempts
  check (window ≥ 1) .attemptWindow
  check (!backoff.isEmpty) .attemptBackoff
  check (lockout ≥ 1) .attemptLockout
  return { maxAttempts, window, backoff, lockout }

structure ChainBackend where
  rpcAddr : String
  auth : String

private def chainBackend (table : Toml.Table) : Except Error ChainBackend := do
  fields table ["rpc_addr", "auth"]
  let rpcAddr ← str table "rpc_addr"
  let auth ← str table "auth"
  -- `MAN-8`: the one spelling `WIR-14` gives an IP literal and its port.
  check (SocketAddress.isLiteral rpcAddr) .backendAddress
  check (!(auth.toList.any Char.isWhitespace)) .backendAuth
  let decoded ← require (Request.decodeBase64 auth.toUTF8) .backendAuth
  check (decoded.data.any (· == 58)) .backendAuth
  return { rpcAddr, auth }

/-- The escape wallet that receives exported CPFP parents for this vault: the recipient its
    credential names, the 32-byte credential that keys the session's proofs, and the link. A
    loopback endpoint is the node's own machine. Any other is dialed over TLS 1.3 and must
    present a certificate with the pinned Ed25519 key. -/
structure EscapeOperator where
  endpoint : String
  credential : ByteArray
  recipient : Nat
  tlsKey : Option ByteArray := none

private def escapeOperator (table : Toml.Table) : Except Error EscapeOperator := do
  fields table ["recipient", "credential_hex", "endpoint", "tls_pubkey_hex"]
  let endpoint ← str table "endpoint"
  let form ← require (SocketAddress.form endpoint) .operatorEndpoint
  let credential ← lowerHex (← str table "credential_hex") 32 .operatorCredential
  let tlsKey ← (entry table "tls_pubkey_hex").mapM fun value =>
    (stringValue value).bind (lowerHex · 32 .operatorTlsKey)
  check (tlsKey.isSome == (form == .routable)) .operatorTlsKey
  return { endpoint, credential, recipient := ← uint 32 table "recipient", tlsKey }

/-- The read credential as a request carries it: `Bearer` and 64 lowercase hex characters. -/
private def readAuth (table : Toml.Table) : Except Error (ByteArray × ByteArray) := do
  fields table ["bearer_hex"]
  let text ← str table "bearer_hex"
  return (← lowerHex text 32 .readAuth, ("Bearer " ++ text).toUTF8)

structure Peer where
  id : Nat
  signing : String
  channelKey : String
  endorsement : String
  endpoints : List String

structure Channel where
  id : Nat
  nodes : List Peer
  expectedManifestHash : String
  maxMsgBytes : Nat
  maxActiveCandidates : Nat
  maxCandidateStoreBytes : Nat
  perPeerQuotaPerMin : Nat
  maxConcurrentRequests : USize
  maxResponseBytes : Nat
  perSendDeadline : Nat

structure Loaded where
  vault : Vault
  coordinator : ByteArray
  network : Network
  policyVersion : Nat
  channel : Option Channel
  chainBackend : Option ChainBackend
  escapeOperator : Option EscapeOperator
  /-- The local `host:port` the routable listener binds, when it is not the first own endpoint. -/
  listenAddr : Option String := none
  /-- The exact `Authorization` value that authenticates a read on the routable listener. -/
  readCredential : Option ByteArray := none
  listenPort : Nat
  /-- The two PIN slots, which the guardian enrolled and holds in memory, never a file. -/
  pinSlots : PinSlots
  pinBudget : Budget.Config
  allowlist : List String
  escapeDescriptor : String
  maxDerivationIndex : Nat
  holdSecs : Nat
  hotMaxPerTx : Nat
  hotMaxPerWindow : Nat
  hotWindowSecs : Nat
  combineSlack : Nat
  maxAge : Nat
  refreshInterval : Nat
  refreshMaxFeerate : Nat
  duressDelay : Nat
  epsilon : Nat
  deliveryHorizon : Nat
  coverage : Nat
  escapeFeerateFloor : Nat

private def readPeer (table : Toml.Table) : Except Error Peer := do
  fields table ["node_id", "signing_pubkey", "channel_pubkey", "channel_endorsement", "endpoints"]
  return {
    id := ← uint 16 table "node_id"
    signing := ← str table "signing_pubkey"
    channelKey := ← str table "channel_pubkey"
    endorsement := ← str table "channel_endorsement"
    endpoints := ← field (listValue stringValue) table "endpoints"
  }

private def readChannel (table : Toml.Table) (nodes : List Toml.Table) : Except Error Channel := do
  fields table ["node_id", "expected_manifest_hash", "max_msg_bytes", "max_active_candidates",
    "max_candidate_store_bytes", "per_peer_quota_per_min", "max_concurrent_channel_requests",
    "max_response_bytes", "per_send_deadline_secs"]
  let usize := fun name default => field (integerValue (some USize.size)) table name (some default)
  let maxConcurrentRequests ←
    (field (integerValue none) table "max_concurrent_channel_requests" (some 64)).mapError
      (fun _ => .concurrency)
  check (maxConcurrentRequests < USize.size) .concurrency
  let expectedManifestHash ← str table "expected_manifest_hash"
  check (!nodes.isEmpty) .missing
  return {
    id := ← uint 16 table "node_id"
    nodes := ← nodes.mapM readPeer
    expectedManifestHash
    maxMsgBytes := ← sealedUint table .maxMsgBytes
    maxActiveCandidates := ← usize "max_active_candidates" 1024
    maxCandidateStoreBytes := ← usize "max_candidate_store_bytes" (64 * 1024 * 1024)
    perPeerQuotaPerMin := ← uint 64 table "per_peer_quota_per_min" (some 600)
    maxConcurrentRequests := maxConcurrentRequests.toUSize
    maxResponseBytes := ← usize "max_response_bytes" 65536
    perSendDeadline := ← uint 64 table "per_send_deadline_secs" (some 5)
  }

private def destination (network : Network) (escape : Bool) (text : String) :
    Except Error String := do
  let malformed := if escape then Error.escapeDescriptor else Error.allowDescriptor
  let parsed ← (DescriptorGrammar.parse text).mapError (fun _ => malformed)
  (DescriptorGrammar.checkDestination parsed.canonical network.flavor).mapError fun
    | .wrongFlavor .xpub => if escape then .escapeTestFlavor else .allowTestFlavor
    | .wrongFlavor .tpub => if escape then .escapeMainFlavor else .allowMainFlavor
    | _ => malformed
  return parsed.canonical

private def tomlError : Toml.Error → Error
  | .syntax => .syntax
  | .duplicate => .duplicate
  | .unknownTable => .unknownTable

/-- Keys that once held a guardian's secrets or their key-derivation costs in its configuration.
    The guardian now keeps its keys and PIN slots in memory, so a file that names one is refused. -/
def retiredKeys : List String :=
  ["node_key_salt", "node_key_ops", "node_key_mem_kib", "pin_slots", "pin_normal_hash", "pin_duress_hash"]

private def checkRetired (doc : Toml.Document) : Except Error Unit := do
  if let some name := retiredKeys.find? fun name => (entry doc.top name).isSome then
    throw (.retiredKey name)
  unless doc.pinSlots.isEmpty do throw (.retiredKey "pin_slots")

/-- A template to endorse holds no secret, neither a retired one nor a live credential. -/
private def checkPublic (doc : Toml.Document) : Except Error Unit := do
  checkRetired doc
  check doc.isPublic .templateSecret

/-- `MAN-33`: the most bytes a node configuration or its template may hold. -/
def maxBytes : Nat := 262144

/-- `MAN-43`: the requester sends only parsed, credential-free templates. -/
def templateFault (input : ByteArray) : Option Error :=
  if input.size > maxBytes then some .oversized else
  match Toml.parse input with
  | .error error => some (tomlError error)
  | .ok doc => match checkPublic doc with
    | .error error => some error
    | .ok () => none

/-- The values of a configuration that the manifest hash does not cover and that the guardian binds
    to the template it endorsed (`MAN-30`, `MAN-36`): the six timing values of `MAN-7` and the PIN
    attempt budget. -/
structure Local where
  holdSecs : Nat
  maxAge : Nat
  combineSlack : Nat
  duressDelay : Nat
  epsilon : Nat
  deliveryHorizon : Nat
  pinBudget : Budget.Config
  deriving BEq

/-- The one line that shows these values to the Operator. -/
def Local.line (values : Local) : String :=
  let budget := values.pinBudget
  s!"hold_secs {values.holdSecs}, max_commitment_age_secs {values.maxAge}, " ++
    s!"combine_slack_secs {values.combineSlack}, duress_delay_secs {values.duressDelay}, " ++
    s!"epsilon_secs {values.epsilon}, delivery_horizon_secs {values.deliveryHorizon}, " ++
    s!"max_attempts {budget.maxAttempts}, window_secs {budget.window}, " ++
    s!"backoff_schedule {budget.backoff}, lockout_secs {budget.lockout}"

private def readLocal (doc : Toml.Document) : Except Error Local := do
  let top := doc.top
  return { holdSecs := ← uint 64 top "hold_secs"
           maxAge := ← uint 64 top "max_commitment_age_secs"
           combineSlack := ← uint 64 top "combine_slack_secs" (some S25.Figures.defaultCombineSlack)
           duressDelay := ← uint 64 top "duress_delay_secs"
           epsilon := ← uint 64 top "epsilon_secs" (some 60)
           deliveryHorizon := ← uint 64 top "delivery_horizon_secs" (some S25.Figures.defaultDeliveryHorizon)
           pinBudget := ← attemptBudget (doc.pinBudget.getD []) }

def Loaded.values (config : Loaded) : Local :=
  let { holdSecs, maxAge, combineSlack, duressDelay, epsilon, deliveryHorizon, pinBudget, .. } := config
  { holdSecs, maxAge, combineSlack, duressDelay, epsilon, deliveryHorizon, pinBudget }

/-- The node's local checks of one document. The PIN slots are never in it. -/
private def parseDocument (doc : Toml.Document) (expected : Nat) : Except Error (PinSlots → Loaded) := do
  let top := doc.top
  let version ← (uint 32 top "protocol_version").mapError (fun _ => .version)
  check (version == expected) .version
  checkRetired doc
  let keys := ["listen_port", "listen_addr", "descriptor",
    "allowlist", "escape_descriptor", "max_derivation_index", "hold_secs", "hot_max_per_tx",
    "hot_max_per_window", "hot_window_secs", "combine_slack_secs", "max_commitment_age_secs",
    "refresh_min_interval_secs", "refresh_max_feerate", "duress_delay_secs", "epsilon_secs",
    "delivery_horizon_secs", "escape_coverage_pct", "escape_feerate_floor", "protocol_version",
    "network", "policy_version", "coordinator_auth_pubkey"]
  fields top keys .unknownTopKey
  if !doc.nodes.isEmpty && doc.channel.isNone then throw .unknownTable
  let listenPort ← uint 16 top "listen_port"
  let coordinatorText ← str top "coordinator_auth_pubkey"
  check (coordinatorText.utf8ByteSize == 66) .coordinatorKey
  let coordinator ← require (DescriptorGrammar.compressedPoint coordinatorText) .coordinatorKey
  let vault ← vault (← str top "descriptor")
  let maxDerivationIndex ← uint 32 top "max_derivation_index"
  let { holdSecs, maxAge, combineSlack, duressDelay, epsilon, deliveryHorizon, pinBudget } ← readLocal doc
  let hotMaxPerTx ← uint 64 top "hot_max_per_tx"
  let hotMaxPerWindow ← uint 64 top "hot_max_per_window"
  let hotWindowSecs ← uint 64 top "hot_window_secs"
  let refreshInterval ← sealedUint top .refreshInterval
  let refreshMaxFeerate ← sealedUint top .refreshMaxFeerate
  let coverage ← sealedUint top .escapeCoverage
  let escapeFeerateFloor ← sealedUint top .escapeFloor
  let policyVersion ← uint 32 top "policy_version"
  check (holdSecs < maxAge) .holdAge
  check (hotWindowSecs ≥ maxAge) .windowAge
  check (hotMaxPerTx > 0) .zeroTxCap
  check (hotMaxPerWindow > 0) .zeroWindowCap
  check (hotMaxPerTx ≤ hotMaxPerWindow) .hotCaps
  check (combineSlack ≥ 20) .combineSlack
  check (refreshInterval > 0) .refreshInterval
  check (refreshMaxFeerate > 0) .refreshFee
  check (epsilon ≤ maxAge) .epsilonAge
  check (duressDelay > 0) .duressZero
  check (duressDelay ≤ maxAge) .duressAge
  if doc.channel.isSome then
    check (deliveryHorizon > 0) .deliveryZero
    check (deliveryHorizon < maxAge) .deliveryAge
  check (51 ≤ coverage && coverage ≤ 100) .coverage
  check (coverage != 100 || escapeFeerateFloor == 0) .completeCoverage
  check (holdSecs + combineSlack ≤ maxAge) .holdSlack
  let network ← readNetwork (← str top "network")
  let escapeDescriptor ← destination network true (← str top "escape_descriptor")
  let allowlist ← (← field (listValue stringValue) top "allowlist").mapM (destination network false)
  check (allowlist.contains escapeDescriptor) .escapeAbsent
  let chainBackend ← doc.chainBackend.mapM chainBackend
  -- `MAN-42`: its wallet signs by itself, so the keys of real coins would be online.
  check (doc.escapeOperator.isNone || network != .bitcoin) .operatorMainnet
  let escapeOperator ← doc.escapeOperator.mapM escapeOperator
  -- An export runs strictly past T + horizon and no later than T + slack.
  check (escapeOperator.isNone || deliveryHorizon < combineSlack) .operatorHorizon
  let listenAddr ← (entry top "listen_addr").mapM stringValue
  let readAuth ← doc.readAuth.mapM readAuth
  -- The read credential authorizes reads only, so it repeats no other secret or digest. The
  -- PIN slot verifiers stay in locked memory: `Keys.checkReadCredential` compares them there.
  if let some (secret, _) := readAuth then
    check (!([coordinator.extract 1 33] ++ escapeOperator.toList.map (·.credential)).contains secret)
      .readAuthReuse
  check (doc.channel.isNone || chainBackend.isSome) .backendMissing
  check (coordinator != vault.user) .coordinatorUser
  check (!vault.signingKeys.contains coordinator) .coordinatorNode
  let channel ← doc.channel.mapM (readChannel · doc.nodes)
  return fun pinSlots => {
    vault, coordinator, network, policyVersion, channel, chainBackend, escapeOperator, listenPort
    listenAddr, readCredential := readAuth.map Prod.snd
    pinSlots, pinBudget, allowlist, escapeDescriptor, maxDerivationIndex
    holdSecs, hotMaxPerTx, hotMaxPerWindow, hotWindowSecs, combineSlack, maxAge
    refreshInterval, refreshMaxFeerate, duressDelay, epsilon, deliveryHorizon
    coverage, escapeFeerateFloor
  }

/-- The manifest a configuration document states, with the texts the shared validator
    compares it against. -/
private def statedManifest (doc : Toml.Document) :
    Except Error (ArtifactSchema.Manifest × String × String × String × String) := do
  let top := doc.top
  let version ← (uint 32 top "protocol_version").mapError (fun _ => .version)
  check (version == Encoding.wireRevision) .version
  let channel ← require doc.channel .channelMissing
  let descriptor ← str top "descriptor"
  let parsed ← vault descriptor
  let .wsh (.orI _ (.andV (.verify (.older lock)) _)) := parsed.descriptor.output |
    throw .descriptorRecovery
  let network ← str top "network"
  let flavor ← readNetwork network
  let escape ← destination flavor true (← str top "escape_descriptor")
  let allowlist ← (← field (listValue stringValue) top "allowlist").mapM (destination flavor false)
  check (allowlist.contains escape) .escapeAbsent
  let coordinator ← str top "coordinator_auth_pubkey"
  let expected ← str channel "expected_manifest_hash"
  let walletId := hexEncode parsed.walletId
  let peers ← doc.nodes.mapM readPeer
  let uintField := fun width name => Int.ofNat <$> uint width top name
  let manifest : ArtifactSchema.Manifest := {
    walletId
    vaultDescriptor := parsed.descriptor.canonical
    manifestHash := expected
    coordinatorAuthPubkey := coordinator
    network
    escapeDescriptor := escape
    hotAllowlist := ((allowlist.filter (· != escape)).eraseDups.mergeSort (· ≤ ·)).toArray
    protocolVersion := version
    t := parsed.threshold
    n := parsed.signingKeys.length
    recoveryTimelock := lock
    maxMsgBytes := Int.ofNat (← sealedUint channel .maxMsgBytes)
    hotMaxPerTx := ← uintField 64 "hot_max_per_tx"
    hotMaxPerWindow := ← uintField 64 "hot_max_per_window"
    hotWindowSecs := ← uintField 64 "hot_window_secs"
    maxDerivationIndex := ← uintField 32 "max_derivation_index"
    escapeFeerateFloor := Int.ofNat (← sealedUint top .escapeFloor)
    escapeCoveragePct := Int.ofNat (← sealedUint top .escapeCoverage)
    policyVersion := ← uintField 32 "policy_version"
    refreshMinIntervalSecs := Int.ofNat (← sealedUint top .refreshInterval)
    refreshMaxFeerate := Int.ofNat (← sealedUint top .refreshMaxFeerate)
    nodes := peers.toArray.map fun peer =>
      ⟨peer.id, peer.signing, peer.channelKey, peer.endpoints.toArray, peer.endorsement⟩
  }
  return (manifest, descriptor, walletId, coordinator, expected)

private def publicSeal (doc : Toml.Document) : Except Error LiveVault := do
  let (manifest, descriptor, walletId, coordinator, expected) ← statedManifest doc
  (validateEndorsed manifest descriptor walletId coordinator expected).mapError
    (Error.sharedManifest ∘ Verifier.Refusal.code)

/-- What a member needs from its unsigned template to endorse: its own public keys as the
    manifest states them, the digest the manifest fixes for its own entry, and the values that
    digest does not cover. -/
structure Unsigned where
  network : Network
  signing : String
  channelKey : String
  digest : ByteArray
  values : Local

/-- The assembly-phase checks of the shared validator on a template without endorsements.
    The stated manifest hash must be the one the template's own fields give. -/
def parseUnsigned (input : ByteArray) : Except Error Unsigned := do
  check (input.size ≤ maxBytes) .oversized
  let doc ← (Toml.parse input).mapError tomlError
  checkPublic doc
  let (manifest, descriptor, walletId, coordinator, expected) ← statedManifest doc
  let shared := Error.sharedManifest ∘ Verifier.Refusal.code
  let checked ← (validateAssembly manifest descriptor walletId coordinator).mapError shared
  check (hexEncode checked.manifestHash == expected) (shared .manifestHashMismatch)
  let top := doc.top
  let id ← uint 16 (← require doc.channel .channelMissing) "node_id"
  let own ← require (manifest.nodes.toList.find? (·.nodeId == Int.ofNat id)) .ownId
  let digest ← require (Seal.endorsement checked.walletId checked.manifestHash own) .ownId
  return { network := ← readNetwork (← str top "network")
           signing := own.signingPubkey, channelKey := own.channelPubkey, digest, values := ← readLocal doc }

/-- The endorsed public seal is checked before the local checks. The PIN slots are the ones the
    guardian holds in memory. -/
def parseRevisionFive (input : ByteArray) (pinSlots : PinSlots) : Except Error (Loaded × LiveVault) := do
  let doc ← (Toml.parse input).mapError tomlError
  let sealed ← publicSeal doc
  return ((← parseDocument doc Encoding.wireRevision) pinSlots, sealed)

/-- `MAN-45` and `MAN-46`: only the routable form admits `listen_addr` and `[read_auth]`. Gives the
    host the listener binds. -/
private def listenHost (routable : Bool) (endpoints : List String) (port : Nat) (listenAddr : Option String)
    (reads : Bool) : Except Error String := do
  check (routable || (listenAddr.isNone && !reads)) .routableOnly
  match listenAddr with
  | none => pure (((endpoints.head?.bind SocketAddress.parse).map (·.host)).getD "")
  | some addr => pure (← require (SocketAddress.bindable addr port) .listenAddr).host

/-- A template with each placeholder replaced by a credential of the right form, so that the local
    checks reach every other value. -/
private def withSamples (doc : Toml.Document) : Toml.Document :=
  let samples := [("auth", "dTpw"), ("bearer_hex", String.join (List.replicate 32 "11")),
    ("credential_hex", String.join (List.replicate 32 "22"))]
  let fill := fun (table : Toml.Table) => table.map fun (name, value) =>
    (name, ((samples.lookup name).map Toml.Value.text).getD value)
  { doc with chainBackend := doc.chainBackend.map fill, readAuth := doc.readAuth.map fill,
             escapeOperator := doc.escapeOperator.map fill }

/-- `MAN-35`'s template check, steps 3 and 4: each credential shows its placeholder, and every
    node-local value passes the check its guardian makes at start. -/
def checkTemplate (doc : Toml.Document) : Except Error Unit := do
  checkPublic doc
  let _ ← parseDocument (withSamples doc) Encoding.wireRevision
  let channel ← require doc.channel .channelMissing
  let own ← require ((← doc.nodes.mapM readPeer).drop (← uint 16 channel "node_id")).head? .ownId
  let listenAddr ← (entry doc.top "listen_addr").mapM stringValue
  discard <| listenHost (own.endpoints.all (SocketAddress.form · == some .routable)) own.endpoints
    (← uint 16 doc.top "listen_port") listenAddr doc.readAuth.isSome

structure Member where
  peer : Peer
  signing : ByteArray
  channelKey : ByteArray

structure Prepared where
  channel : Channel
  members : List Member
  own : Member
  /-- The manifest pins routable endpoints, so every channel link runs TLS 1.3. -/
  routable : Bool := false
  /-- The local host the routable listener binds: an IP literal without brackets, a wildcard
      address, or this node's own first pinned host name. -/
  listenHost : String := "127.0.0.1"

/-- MAN-11's checks that precede the use of the local signing key. -/
def Loaded.prepare (cfg : Loaded) : Except Error Prepared := do
  let channel ← require cfg.channel .channelMissing
  check (channel.perSendDeadline > 0) .sendDeadline
  check (cfg.listenPort > 0) .listenPort
  check (channel.nodes.length == cfg.vault.signingKeys.length) .nodeCount
  check (channel.nodes.map (·.id) == List.range channel.nodes.length) .nodeOrder
  for (peer, expected) in channel.nodes.zip cfg.vault.signingKeys do
    check (hexDecode peer.signing == some expected) .nodeSigning
  let members ← (channel.nodes.zip cfg.vault.signingKeys).mapM fun (peer, signing) => do
    let channelKey ← require (DescriptorGrammar.compressedPoint peer.channelKey) .nodeChannelKey
    check (channelKey != cfg.coordinator) .nodeChannelCoordinator
    return { peer, signing, channelKey }
  let mut used := []
  let mut forms := []
  for peer in channel.nodes do
    check (!peer.endpoints.isEmpty) .endpointEmpty
    for endpoint in peer.endpoints do
      check (SocketAddress.parse endpoint).isSome .endpointSyntax
      let form ← require (SocketAddress.form endpoint) .endpointLoopback
      check (forms.all (· == form)) .endpointLoopback
      forms := [form]
    check (!(peer.endpoints.any used.contains)) .endpointShared
    used := peer.endpoints ++ used
  let own ← require (members.drop channel.id).head? .ownId
  let routable := forms == [.routable]
  let listenHost ← listenHost routable own.peer.endpoints cfg.listenPort cfg.listenAddr cfg.readCredential.isSome
  return { channel, members, own, routable, listenHost }

/-- V9: a mainnet configuration runs only under the explicit pilot setting, and under no test override of
    the guardian's ceremony (`MAN-38`). -/
def checkPilot (network : Network) (pilot overridden : Bool) : Except Error Unit :=
  match network with
  | .bitcoin => do
    check pilot .mainnetPilot
    check (!overridden) .mainnetOverride
  | _ => pure ()

def Loaded.checkChannelKey (cfg : Loaded) (prepared : Prepared) (localChannel : ByteArray) :
    Except Error Unit := do
  check (localChannel != cfg.coordinator) .coordinatorLocalChannel
  check (prepared.own.channelKey == localChannel) .ownChannel
  let bound := fun (endpoint : String) => (SocketAddress.parse endpoint).any (·.port == cfg.listenPort)
  check (prepared.own.peer.endpoints.any bound) .ownEndpoint
  check (prepared.own.peer.endpoints.head?.any bound) .ownFirstEndpoint

end Node.Configuration
