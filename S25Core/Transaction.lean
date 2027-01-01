prelude
import S25Core.Figures
import Init.Data.List
import Init.Data.ByteArray
import Init.Data.Sum
import Init.Data.UInt.Basic
import Init.TacticsExtra
import Init.ByCases
import Init.RCases

namespace S25

abbrev NodeId := Nat
abbrev Digest := Nat
abbrev Bytes := List UInt8
abbrev Nonce := Bytes
abbrev Signature := Bytes

structure Outpoint where
  txid : Digest
  index : Nat
  deriving DecidableEq, BEq, Repr

structure Input where
  point : Outpoint
  sequence : Nat := 0xfffffffd
  deriving DecidableEq, BEq, Repr

structure Output where
  script : Bytes
  amount : Nat
  deriving DecidableEq, BEq, Repr

structure UnsignedTx where
  version : Nat := 2
  locktime : Nat := 0
  inputs : List Input
  outputs : List Output
  deriving DecidableEq, BEq, Repr

structure InputFact where
  point : Outpoint
  amount : Nat
  script : Bytes
  witnessScript : Bytes
  deriving DecidableEq, BEq, Repr

inductive Role where
  | hot | escape | refresh
  deriving DecidableEq, BEq, Repr

instance : Repr ByteArray := ⟨fun bytes => reprPrec bytes.data⟩

structure RawMember where
  /-- The PSBT as it arrived. The history keeps it for the guardian's life, and a list would take 24 bytes
      of memory for each one that `historyBytes` counts. -/
  bytes : ByteArray
  tx : UnsignedTx
  facts : List InputFact
  userSigs : List Signature
  hasNonWitnessUtxo : Bool := false
  sizeLower : Nat
  sizeUpper : Nat
  retainedBytes : Nat
  missingWitness : List Nat := []
  changeHints : List Nat := []
  outputMapsOk : Bool := true
  deriving DecidableEq, BEq, Repr

structure Member where
  node : NodeId
  signer : Digest
  deriving DecidableEq, BEq, Repr

/-- The connection a request arrives on, as the transport authenticated it: plaintext loopback, or
TLS 1.3 with mutual authentication, named by the endpoint it terminates at and the key its
peer's certificate is bound to. -/
inductive Link where
  | loopback
  | mutualTls (endpoint peerKey : Digest)
  deriving DecidableEq, BEq, Repr

/-- What the manifest seals for one node's link: its endorsed channel key and its endpoints. -/
structure PeerPin where
  node : NodeId
  channelKey : Digest
  endpoints : List Digest
  deriving DecidableEq, BEq, Repr

/-- The two endpoint forms a manifest may pin. -/
inductive Transport where
  | loopback
  | routable (pins : List PeerPin)
  deriving DecidableEq, BEq, Repr

/-- `[escape_operator]` as one node holds it: the recipient its credential names and the link it
is reached on. -/
structure EscapeOperator where
  recipient : Nat
  link : Link
  deriving DecidableEq, BEq, Repr

/-- Bitcoin Core's default dust relay feerate, `DUST_RELAY_TX_FEE`, in sat per 1000 vB. -/
def dustRelayFee : Nat := 3000

/-- The length of a Bitcoin CompactSize prefix for `n`. -/
def compactSizeLength (n : Nat) : Nat :=
  if n < 253 then 1 else if n ≤ 0xffff then 3 else if n ≤ 0xffffffff then 5 else 9

/-- Core's `CScript::IsWitnessProgram`: 4 to 42 bytes, a version opcode (`OP_0` or `OP_1`
to `OP_16`), then one direct push of the rest of the script. -/
def witnessProgram (script : Bytes) : Bool :=
  match script with
  | version :: push :: _ =>
    decide (4 ≤ script.length ∧ script.length ≤ 42 ∧
      (version.toNat = 0 ∨ (0x51 ≤ version.toNat ∧ version.toNat ≤ 0x60)) ∧
      push.toNat + 2 = script.length)
  | _ => false

/-- Core's `CScript::IsUnspendable`: an `OP_RETURN` script, or one over `MAX_SCRIPT_SIZE`. -/
def unspendableScript (script : Bytes) : Bool :=
  script.head? == some 0x6a || decide (10000 < script.length)

/-- `CHN-19`: Bitcoin Core's `GetDustThreshold` for an output paying `script` at the relay
feerate `relay` (sat per 1000 vB): the output's serialized size plus the size of the input
that would spend it (67 vB for a witness program, 148 bytes otherwise), times the rate,
rounded up. An unspendable script has threshold 0. At `dustRelayFee` this gives P2WPKH 294,
P2WSH and P2TR 330, P2SH 540 and P2PKH 546 sat; any other script follows the same rule. -/
def dustThresholdAt (relay : Nat) (script : Bytes) : Nat :=
  if unspendableScript script then 0 else
    let spend := if witnessProgram script then 32 + 4 + 1 + 107 / 4 + 4 else 32 + 4 + 1 + 107 + 4
    let size := 8 + compactSizeLength script.length + script.length + spend
    (relay * size + 999) / 1000

/-- The dust threshold every component uses: Core's default policy (`minimal_non_dust`). -/
def dustThreshold (script : Bytes) : Nat := dustThresholdAt dustRelayFee script

/-- `CHN-19`: a positive output at or above its own script's dust threshold, equality passing.
The node's core and the offline validator both decide dust with this one function. -/
def aboveDust (relay : Nat) (o : Output) : Bool :=
  decide (dustThresholdAt relay o.script ≤ o.amount ∧ 0 < o.amount)

structure Policy where
  wallet : Digest
  policyVersion : Nat
  members : List Member
  threshold : Nat
  vaultScripts : List (Bytes × Bytes)
  escapeScripts : List Bytes
  hotScripts : List Bytes
  hold : Nat
  slack : Nat
  duressDelay : Nat
  epsilon : Nat
  deliveryHorizon : Nat
  maxAge : Nat
  hotWindow : Nat
  hotMaxTx : Nat
  hotMaxWindow : Nat
  refreshAge : Nat
  refreshRate : Nat
  escapeCoverage : Nat
  escapeFloor : Nat
  maxMessage : Nat := 1048576
  /-- The dust relay feerate `CHN-19` applies, in sat per 1000 vB: Core's default. -/
  dustRelay : Nat := dustRelayFee
  transport : Transport := .loopback
  escapeOperator : Option EscapeOperator := none
  deriving DecidableEq, BEq, Repr

abbrev maxU64 : Nat := 2^64 - 1

def Policy.valid (p : Policy) : Bool :=
  let ids := p.members.map Member.node
  let signers := p.members.map Member.signer
  decide (ids.Nodup ∧ signers.Nodup ∧ 2 ≤ p.threshold ∧
    p.members.length = 2 * p.threshold - 1 ∧ p.members.length ≤ 15 ∧
    p.policyVersion < 2^32 ∧ 0 < p.hotMaxTx ∧ p.hotMaxTx ≤ p.hotMaxWindow ∧
    p.maxAge ≤ p.hotWindow ∧ 51 ≤ p.escapeCoverage ∧ p.escapeCoverage ≤ 100 ∧
    (p.escapeCoverage < 100 ∨ p.escapeFloor = 0) ∧ 511 ≤ p.maxMessage ∧
    (p.escapeOperator = none ∨ p.deliveryHorizon < p.slack) ∧ 0 < p.duressDelay)

def Transport.pinned : Transport → List PeerPin
  | .loopback => []
  | .routable pins => pins

/-- The handshake half of a link's admission, decided before any request byte is read. Loopback
is admitted only where the manifest pins the loopback form. TLS is admitted only where the
connection ends at an endpoint pinned for this node and the peer's certificate is bound to a
channel key the manifest seals. -/
def Policy.pinsLink (p : Policy) (self : NodeId) : Link → Bool
  | .loopback => decide (p.transport = .loopback)
  | .mutualTls endpoint key =>
    match p.transport with
    | .loopback => false
    | .routable pins =>
      pins.any (fun pin => pin.node == self && pin.endpoints.contains endpoint) &&
        pins.any (fun pin => pin.channelKey == key && p.members.any (fun member => member.node == pin.node))

/-- The envelope half: over TLS the certificate's key is the one sealed for the envelope's sender. -/
def Policy.bindsSender (p : Policy) (sender : NodeId) : Link → Bool
  | .loopback => true
  | .mutualTls _ key => p.transport.pinned.any (fun pin => pin.node == sender && pin.channelKey == key)

def Policy.admitsLink (p : Policy) (self sender : NodeId) (link : Link) : Bool :=
  p.pinsLink self link && p.bindsSender sender link

structure Limits where
  candidates : Nat := 1024
  candidateBytes : Nat := 67108864
  channelPermits : Nat := 64
  nonceSlots : Nat := 4096
  ledgerSlots : Nat := 4096
  pendingSlots : Nat := 4096
  historySlots : Nat := 4096
  historyBytes : Nat := 128 * 1024 * 1024
  historyReferences : Nat := 262144
  historyVariants : Nat := 65536
  historyEdges : Nat := 262144
  historySelections : Nat := 4096
  outboxBytes : Nat := 67108864
  /-- What the whole charge may be after a relay. The rest of `outboxBytes` is for partials. -/
  relayBytes : Nat := 58720256
  alerts : Nat := 1024
  deriving DecidableEq, BEq, Repr

inductive PinVerdict where
  | normal | duress | invalid
  deriving DecidableEq, BEq, Repr

structure AuthFields where
  revision : Nat := 5
  nonce : Nonce
  expiry : Nat
  policyVersion : Nat
  coordSig : Signature
  shapeBytes : Nat
  deriving DecidableEq, BEq, Repr

structure SpendRequest where
  auth : AuthFields
  hot : RawMember
  escape : RawMember
  pin : Bytes
  deriving DecidableEq, BEq, Repr

structure RefreshRequest where
  auth : AuthFields
  refresh : RawMember
  deriving DecidableEq, BEq, Repr

inductive Request where
  | spend (request : SpendRequest)
  | refresh (request : RefreshRequest)
  deriving DecidableEq, BEq, Repr

structure Commitment where
  wallet : Digest
  policyVersion : Nat
  unsigned : UnsignedTx
  fee : Nat
  expiry : Nat
  deriving DecidableEq, BEq, Repr

/-- Deterministic cryptographic operations over typed, ordered preimages. -/
structure Crypto where
  commitHash : Commitment → Digest
  txid : UnsignedTx → Digest
  userSigHash : List Signature → Digest
  signingMessage : UnsignedTx → InputFact → Nat → Digest
  verifyUser : Digest → Signature → Bool
  verifyShare : Digest → Digest → Signature → Bool
  signShare : Digest → Digest → Option Signature
  checkCoordinator : Digest → Request → Bool
  -- The stretch uses the canonical authenticated body, excluding its signature.
  carrierHash : SpendRequest → Digest
  signatureTag : Signature → Digest
  claimTag : Digest → Digest
  pinVerdict : Bytes → PinVerdict

structure Config where
  policy : Policy
  member : Member
  limits : Limits
  crypto : Crypto
  valid : policy.valid = true
  membership : member ∈ policy.members

structure CheckedTx where
  private mk ::
  commitId : Digest
  txid : Digest
  wallet : Digest
  policyVersion : Nat
  tx : UnsignedTx
  inputFacts : List InputFact
  userSigs : List Signature
  userSigHash : Digest
  txClass : Role
  outflow : Nat
  fee : Nat
  expiry : Nat
  sizeLower : Nat
  sizeUpper : Nat
  retainedBytes : Nat
  deriving DecidableEq, BEq, Repr

def CheckedTx.inputs (c : CheckedTx) : List Outpoint := c.inputFacts.map InputFact.point

/-- What a Hot spend takes out of the vault: its destination outputs and its miner fee. -/
def CheckedTx.hotCharge (c : CheckedTx) : Nat := c.outflow + c.fee

def Policy.vault (p : Policy) (o : Output) : Bool :=
  p.vaultScripts.any (fun entry => entry.1 == o.script)

def Policy.escape (p : Policy) (o : Output) : Bool := p.escapeScripts.contains o.script

/-- `CHN-19` at the policy's dust relay feerate (`aboveDust`). -/
def Policy.aboveDust (p : Policy) (o : Output) : Bool := S25.aboveDust p.dustRelay o

def Policy.destinations (p : Policy) (tx : UnsignedTx) : List Output :=
  tx.outputs.filter (fun o => !p.vault o)

def Policy.classify (p : Policy) (tx : UnsignedTx) : Option Role :=
  let targets := p.destinations tx
  if targets.isEmpty then some .refresh
  else if targets.all p.escape then some .escape
  else if targets.all (fun o => p.hotScripts.contains o.script) then some .hot
  else none

def inputValue (facts : List InputFact) : Nat := (facts.map InputFact.amount).sum

def outputValue (outputs : List Output) : Nat := (outputs.map Output.amount).sum

def RawMember.identity (cfg : Config) (expiry : Nat) (m : RawMember) : Digest :=
  cfg.crypto.commitHash ⟨cfg.policy.wallet, cfg.policy.policyVersion, m.tx,
    inputValue m.facts - outputValue m.tx.outputs, expiry⟩

def Signature.sighashAll (sig : Signature) : Bool := sig.getLast? == some 1

def userWitnessesOk (cfg : Config) (tx : UnsignedTx) (facts : List InputFact) (sigs : List Signature) : Bool :=
  !facts.isEmpty && facts.length == sigs.length &&
    ((facts.zip sigs).zipIdx).all (fun ((fact, sig), index) =>
      sig.sighashAll && cfg.crypto.verifyUser (cfg.crypto.signingMessage tx fact index) sig)

/-- An input with no `witness_utxo` states no value to sign over, so its signature does not verify
whatever stands in its fact (`SPN-26`). -/
def RawMember.userSigOk (cfg : Config) (m : RawMember) : Bool :=
  m.missingWitness.isEmpty && userWitnessesOk cfg m.tx m.facts m.userSigs

def CheckedTx.userSigOk (cfg : Config) (m : CheckedTx) : Bool :=
  userWitnessesOk cfg m.tx m.inputFacts m.userSigs

structure Coin where
  fact : InputFact
  confirmingMtp : Option Nat
  deriving DecidableEq, BEq, Repr

inductive Refusal where
  | malformed | headerFraming | messageFit | lockdown | coordinator | version | protocolVersion | nonceShape
  | expiry | nonceReplay | nonceCapacity | outboxCapacity | horizon
  | pin | pinBudget | storeCapacity | preflight | unknownInput | userSignature | sighash
  | txShape | missingWitness | prevout | destination | txClass | fee | hotBudget | hotVelocity
  | escapeCoverage | schedule | signing | identity | candidateCapacity
  | refreshSubordinated | refreshTooSoon | refreshRate | replacement
  | channelAuth | channelStale | channelReplay | unknownCandidate
  | channelWallet | channelManifest | channelRecipient | channelSender
  | channelPayload | channelType | channelOversized
  | wallet | signer | txid | witnessHash | inputIndex | partialSignature
  | eligibility | evidence | quorum | operator | queue | integrity | saturated
  deriving DecidableEq, BEq, Repr

/-- `CHN-23`: a Spend and its Escape are over the same coins. No member names a coin twice. -/
def CheckedTx.sameCoins (hot escape : CheckedTx) : Bool :=
  let (ours, theirs) := (hot.tx.inputs.map Input.point, escape.tx.inputs.map Input.point)
  ours == theirs || (ours.length == theirs.length && ours.all theirs.contains)

def RawMember.prevoutMismatch (m : RawMember) (coins : List Coin) (idx : Nat) (f : InputFact) : Bool :=
  !m.missingWitness.contains idx &&
    (coins.find? (fun c => c.fact.point == f.point)).any (fun c => c.fact != f)

/-- The checks in `SPN-26`'s order: signatures, prevouts, policy evaluation up to the Hot budget
(`POL-6`), then the shape and the class. The first refuses a member with no input to sign, or whose maps do
not pair with its inputs; the rest of `POL-7` follows the signatures and the prevouts. Its row for a
missing `witness_utxo` is not here, because the signature check has refused that member. That check reads
every sighash type before it verifies a signature. -/
def checkedMember (cfg : Config) (expiry : Nat) (role : Role) (m : RawMember)
    (coins : List Coin) (unconfirmed : List Outpoint) : Except Refusal CheckedTx := do
  let p := cfg.policy
  if m.tx.inputs.isEmpty || m.facts.length != m.tx.inputs.length then throw .txShape
  if m.userSigs.any (fun sig => !sig.isEmpty && !sig.sighashAll) then throw .sighash
  if !m.userSigOk cfg then throw .userSignature
  if m.facts.zipIdx.any (fun (f, idx) => m.prevoutMismatch coins idx f) then
    throw .prevout
  if m.tx.outputs.isEmpty || !m.outputMapsOk then throw .txShape
  if !m.facts.all (fun f => p.vaultScripts.contains (f.script, f.witnessScript)) then throw .unknownInput
  if !m.facts.all (fun f => (coins.any (fun c => c.fact.point == f.point)) ||
      unconfirmed.contains f.point) then throw .replacement
  let total := inputValue m.facts
  let output := outputValue m.tx.outputs
  if m.tx.outputs.any (fun o => !p.vault o && !p.escape o && !p.hotScripts.contains o.script) then
    throw .destination
  if output > total then throw .txShape
  let fee := total - output
  if 10 * fee > total then throw .fee
  let outflow := outputValue (p.destinations m.tx)
  let classified := p.classify m.tx
  if classified == some .hot && outflow + fee > p.hotMaxTx then throw .hotBudget
  if !(m.tx.inputs.map Input.point == m.facts.map InputFact.point &&
      decide ((m.facts.map InputFact.point).Nodup) &&
      m.tx.version == 2 && m.tx.locktime == 0 &&
      m.tx.outputs.all p.aboveDust &&
      decide (total ≤ maxU64 ∧ 0 < m.sizeLower ∧
        m.sizeLower ≤ m.sizeUpper ∧ m.sizeUpper ≤ 100000)) then
    throw .txShape
  if !(decide (classified = some role ∧ (m.tx.outputs.filter p.vault).length ≤ m.tx.inputs.length)) then
    throw .txClass
  if role != .hot && !m.tx.inputs.all (fun i => i.sequence == 0xfffffffd) then
    throw .txShape
  if role == .escape && outflow * 100 < total * p.escapeCoverage then throw .escapeCoverage
  if role == .refresh && m.tx.inputs.length > 24 then throw .txClass
  return ⟨m.identity cfg expiry, cfg.crypto.txid m.tx, p.wallet, p.policyVersion,
    m.tx, m.facts, m.userSigs, cfg.crypto.userSigHash m.userSigs, role, outflow, fee,
    expiry, m.sizeLower, m.sizeUpper, m.retainedBytes⟩

end S25
