prelude
import S25Core

namespace S25.Exhibits

def vaultScript : Bytes := [1]
def witnessScript : Bytes := [2]
def hotScript : Bytes := [3]
def escapeScript : Bytes := [4]
def wallet : Digest := 91

def members : List Member := [⟨1, 11⟩, ⟨2, 12⟩, ⟨3, 13⟩, ⟨4, 14⟩, ⟨5, 15⟩]

def policy : Policy := {
  wallet, policyVersion := 7, members, threshold := 3
  vaultScripts := [(vaultScript, witnessScript)]
  escapeScripts := [escapeScript]
  hotScripts := [hotScript]
  hold := 20, slack := 8, epsilon := 3, duressDelay := 50
  deliveryHorizon := 4, maxAge := 200, hotWindow := 200
  hotMaxTx := 850, hotMaxWindow := 1700
  refreshAge := 10, refreshRate := 2
  escapeCoverage := 95, escapeFloor := 1, dustRelay := 0
  escapeOperator := some ⟨70, .loopback⟩
}

/-- The fixture's own timings on loopback, the default node-local timings, or the fixture on
routable endpoints. -/
inductive Deployment where
  | fixture | defaults | routable
  deriving DecidableEq, BEq, Repr

def pins : List PeerPin := members.map (fun m => ⟨m.node, 20 + m.node, [100 + m.node]⟩)

def policyOf : Deployment → Policy
  | .fixture => policy
  | .defaults =>
    { policy with slack := Figures.defaultCombineSlack, deliveryHorizon := Figures.defaultDeliveryHorizon }
  | .routable => { policy with transport := .routable pins, escapeOperator := some ⟨70, .mutualTls 170 71⟩ }

def out (script : Bytes) (amount : Nat) : Output := ⟨script, amount⟩

def txnId (tx : UnsignedTx) : Digest :=
  let inputs := tx.inputs.foldl (fun id i => id * 131 + i.point.txid * 31 + i.point.index) 0
  tx.outputs.foldl (fun id o =>
    id * 4001 + o.amount * 7 + (o.script.headD 0).toNat) inputs

def fixtureSignature (signer message : Digest) : Signature :=
  [signer.toUInt8, message.toUInt8, (message / 256).toUInt8, 1]

/-- Reads the amount of the input it signs, as `CHN-11`'s sighash does. -/
def fixtureMessage (tx : UnsignedTx) (fact : InputFact) (index : Nat) : Digest :=
  (txnId tx * 17 + index) * 257 + fact.amount

def alternateWitness (sig : Signature) : Signature := sig.dropLast ++ [77, 1]

def checkSignature (signer message : Digest) (sig : Signature) : Bool :=
  let expected := fixtureSignature signer message
  sig == expected || sig == alternateWitness expected

def crypto (swapped : Bool) : Crypto := {
  commitHash := fun c => txnId c.unsigned * 1024 + c.expiry
  txid := txnId
  userSigHash := fun sigs => (sigs.flatten.foldl (fun a b => 257 * a + b.toNat) 0)
  signingMessage := fixtureMessage
  verifyUser := checkSignature 99
  verifyShare := checkSignature
  signShare := fun signer msg => some (fixtureSignature signer msg)
  checkCoordinator := fun w req => w == wallet && ([31, 32, 33, 34] : List UInt8).any (fun sig =>
    req.auth.coordSig == [sig])
  carrierHash := fun r =>
    let seed := txnId r.hot.tx * 65537 + txnId r.escape.tx + r.auth.expiry * 59 + r.auth.policyVersion
    (r.auth.nonce ++ r.pin ++ r.hot.bytes.data.toList ++ r.escape.bytes.data.toList).foldl (fun a b => a * 257 + b.toNat) seed
  signatureTag := fun sig => sig.foldl (fun a b => a * 257 + b.toNat) 1
  claimTag := fun tag => tag * 31 + 5
  pinVerdict := fun pin =>
    if pin == [7] then if swapped then .duress else .normal
    else if pin == [8] then if swapped then .normal else .duress
    else .invalid
}

def mkConfig (m : Member) (hm : m ∈ members) (swapped : Bool) (limits : Limits)
    (deployment : Deployment := .fixture) : Config :=
  ⟨policyOf deployment, m, limits, crypto swapped, by cases deployment <;> decide,
    by cases deployment <;> exact hm⟩

def federation (swapped := false) (limits : Limits := {}) (deployment : Deployment := .fixture) :
    FederationConfig := {
  policy := policyOf deployment
  nodes := members.attach.map (fun m => mkConfig m.val m.property swapped limits deployment)
  membership := by cases deployment <;> rfl
  sealed := by
    intro c h
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp h
    rfl
}

def config (swapped := false) (limits : Limits := {}) (deployment : Deployment := .fixture) : Config :=
  mkConfig ⟨1, 11⟩ (by simp [members]) swapped limits deployment

def point (txid : Digest) : Outpoint := ⟨txid, 0⟩
def coin (txid amount : Nat) : InputFact := ⟨point txid, amount, vaultScript, witnessScript⟩
def firstCoin : InputFact := coin 10 1000
def nextCoin : InputFact := coin 20 1000

def member (facts : List InputFact) (outputs : List Output) (rawTag : UInt8) : RawMember :=
  let tx : UnsignedTx := { inputs := facts.map (fun f => {point := f.point}), outputs }
  let sigs := facts.zipIdx.map (fun (f, index) => fixtureSignature 99 (fixtureMessage tx f index))
  { bytes := ⟨#[rawTag]⟩, tx, facts, userSigs := sigs, sizeLower := 48, sizeUpper := 50, retainedBytes := 1024 }

def auth (nonce : UInt8) (expiry : Nat) : AuthFields :=
  { nonce := [nonce], expiry, policyVersion := policy.policyVersion, coordSig := [31], shapeBytes := 1000 }

def spending (nonce pin : UInt8) (amount := 800) (expiry := 150) : SpendRequest :=
  { auth := auth nonce expiry, pin := [pin],
    hot := member [firstCoin] [out hotScript amount, out vaultScript (950 - amount)] nonce,
    escape := member [firstCoin] [out escapeScript 950] (nonce + 1) }

def spend : SpendRequest := spending 1 7

def sameBytesNewNonce (req : SpendRequest) (nonce : UInt8) : SpendRequest :=
  { req with auth := { req.auth with nonce := [nonce] } }

def witnessRetry : SpendRequest :=
  { spend with
    auth := auth 3 150
    hot := { spend.hot with bytes := ⟨#[9]⟩, userSigs := spend.hot.userSigs.map alternateWitness }
    escape := { spend.escape with bytes := ⟨#[10]⟩, userSigs := spend.escape.userSigs.map alternateWitness } }

def refresh (nonce : UInt8) (expiry := 150) : RefreshRequest :=
  ⟨auth nonce expiry, member [nextCoin] [out vaultScript 950] nonce⟩

/-- The fixture's chain view, whose standalone requirement is `rate` sat/vB. -/
def chain (rate := 1) (stamp := 1) : ChainView := {
  stamp, fresh := true, prevouts := [⟨firstCoin, some 80⟩, ⟨nextCoin, some 80⟩],
  watched := [firstCoin], tipMtp := some 100, standaloneRate := some (1000 * rate), packageChecked := true
}

def timeEnv (wall mono : Nat) (view : ChainView := chain) : StepEnv :=
  { rawWall := wall, nowEff := wall, nowMono := mono, chanHighWater := wall, preflight := view }

def token (gen : Nat) (source := Surface.sign) : SpendToken := ⟨source, 0, gen⟩

def tryAction (cfg : FederationConfig) (world : Federation) (node : NodeId) (e : StepEnv)
    (a : Action) : Federation :=
  world.step cfg (.attempt node e a)

def doSpend (cfg : FederationConfig) (world : Federation) (node : NodeId)
    (e : StepEnv) (req : SpendRequest) : Federation :=
  let owner := token (req.auth.nonce.headD 0).toNat
  let ready := tryAction cfg world node e (.acquireSpendToken owner)
  tryAction cfg ready node e (.ingressSpend owner req)

def stageAll (cfg : FederationConfig) (world : Federation) (env : StepEnv)
    (req : SpendRequest) : Federation :=
  [1, 2, 3, 4, 5].foldl (fun w node => doSpend cfg w node env req) world

def transfer (cfg : FederationConfig) (world : Federation) (source target : NodeId)
    (nonce : UInt8) (env : StepEnv) (acceptFrame : Request ⊕ PartialMessage → Bool) : Federation :=
  let frame := world.inTransit.zipIdx.find? (fun (f, _) =>
    f.peer == source && f.recipient == target && acceptFrame f.carrier)
  match frame with
  | none => world
  | some (_, idx) =>
    let hdr : ChannelHeader := { peer := source, authOk := true, nonce := nonce :: List.replicate 15 0, sentAt := env.rawWall }
    world.step cfg (.deliver idx hdr (token nonce.toNat .channel) env)

def carrier (req : SpendRequest) : Request ⊕ PartialMessage → Bool
  | .inl (.spend carried) => carried == req
  | _ => false

def held (cfg : FederationConfig) (world : Federation) (node a b : NodeId)
    (env : StepEnv) (req : SpendRequest) : Federation :=
  let nonce := 20 + 4 * req.auth.nonce.headD 0
  let first := transfer cfg world a node nonce env (carrier req)
  transfer cfg first b node (nonce + 1) env (carrier req)

def stateAt (world : Federation) (node : NodeId := 1) : NodeState :=
  (world.lookup node).getD {}

def lastBody (world : Federation) : Option ObservationBody :=
  (world.observations.getLast?).map (fun obs => obs.2.body)

def hotId (req : SpendRequest := spend) : Digest := req.hot.identity config req.auth.expiry
def escapeId (req : SpendRequest := spend) : Digest := req.escape.identity config req.auth.expiry

def stageSpend (cfg : FederationConfig) (req : SpendRequest := spend) : Federation :=
  stageAll cfg (Federation.initial cfg) (timeEnv 100 5) req

def openSpend (cfg : FederationConfig) (req : SpendRequest := spend) : Federation :=
  let stage := stageSpend cfg req
  let one := held cfg stage 1 2 3 (timeEnv 105 10) req
  let two := held cfg one 2 1 3 (timeEnv 105 10) req
  held cfg two 3 1 2 (timeEnv 105 10) req

def authorizeAt (cfg : FederationConfig) (world : Federation) (node : NodeId) (env : StepEnv)
    (member : Digest) (mode : PartialMode) : Federation :=
  let preWitness := (Candidate.find (stateAt world node) member).map
    (fun c => ⟨c.gen, c.checked, env.preflight.stamp⟩)
  tryAction cfg world node { env with preflight := { env.preflight with preWitness } }
    (.authorizePartial member mode)

def sendShares (cfg : FederationConfig) (world : Federation) (member : Digest)
    (source recipient : NodeId) (env : StepEnv) : Federation :=
  let new := authorizeAt cfg world source env member (.publicTransport recipient)
  let journal := (stateAt new source).effectJournal
  let ids := (journal.queue.filter (fun q => q.recipient == recipient && q.row.member.commitId == member)).map QueueEntry.id
  ids.foldl (fun w id => tryAction cfg w source env (.dispatchPartial id)) new

def deliverShares (cfg : FederationConfig) (world : Federation) (member : Digest)
    (source recipient : NodeId) (env : StepEnv) : Federation :=
  transfer cfg world source recipient 90 env (fun box =>
    match box with | .inr p => p.member == member | _ => false)

def localQuorum (cfg : FederationConfig) (world : Federation) (member : Digest)
    (env : StepEnv) : Federation :=
  let self := authorizeAt cfg world 1 env member .localWitness
  let first := sendShares cfg self member 2 1 env
  let second := sendShares cfg first member 3 1 env
  let received := deliverShares cfg second member 2 1 env
  deliverShares cfg received member 3 1 env

def withFinal (world : Federation) (member : Digest) (env : StepEnv)
    (standalone := true) (session : Option OperatorSession := none)
    (result : BackendResult := .broadcast) : StepEnv :=
  let state := stateAt world
  let evidence := do
    let c ← Candidate.find state member
    let finalized ← state.finalize config c
    some (⟨env.preflight.stamp, finalized, 50, true, standalone, !standalone, true⟩ : FinalEvidence)
  { env with preflight := { env.preflight with finalEvidence := evidence, operator := session, result } }

/-- The escape operator's session for `req`'s Escape, as the node authenticated it. -/
def custodianSession (cfg : FederationConfig) (world : Federation) (req : SpendRequest := spend) :
    Option OperatorSession := do
  let c ← Candidate.find (stateAt world) (escapeId req)
  let operator ← cfg.policy.escapeOperator
  some ⟨cfg.policy.wallet, operator.recipient, c.checked.txid, operator.link, true, true⟩

def proposeAndSend (cfg : FederationConfig) (world : Federation) (member : Digest)
    (env : StepEnv) : Federation :=
  let proposed := tryAction cfg world 1 env (.proposeAssemble member)
  let id := (stateAt proposed).effectJournal.cursor
  tryAction cfg proposed 1 env (.handoffEffect id)

end S25.Exhibits
