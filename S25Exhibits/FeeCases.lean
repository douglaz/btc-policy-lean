prelude
import S25Exhibits.CarrierCases

namespace S25.Exhibits

/-- The smallest and the largest federation, `2` of `3` and `8` of `15`, whose sealed floor is the
    rate the Escape was composed at. -/
def feePolicy (largest operator : Bool) : Policy :=
  let threshold := if largest then Figures.maxT else Figures.minT
  { policy with
    threshold, escapeFloor := 10
    members := (List.range (Figures.nOf threshold)).map (fun i => ⟨i + 1, i + 11⟩)
    escapeOperator := if operator then policy.escapeOperator else none }

/-- Node 1, or node 2 with `second`. The table is node-local, so the two can differ in it (`MAN-42`). -/
def feeConfig (largest operator : Bool) (second := false) : Config :=
  ⟨feePolicy largest operator, if second then ⟨2, 12⟩ else ⟨1, 11⟩, {}, crypto true,
    by cases largest <;> cases operator <;> decide,
    by cases largest <;> cases operator <;> cases second <;> first | exact .head _ | exact .tail _ (.head _)⟩

def feeCoin : InputFact := coin 10 100000

/-- `CHN-34`'s bounds for an Escape of one input and one output, 82 bytes without its witness, whose
    user signature takes 72 bytes. -/
def feeSizes (p : Policy) : Nat × Nat :=
  let vsize (witness : Nat) := (4 * 82 + 2 + witness + 3) / 4
  let n := p.members.length
  (vsize (10 * p.threshold + 72 + 34 * n + 160), vsize (73 * p.threshold + 34 * n + 232))

/-- A Spend whose Escape pays 10 sat for each vbyte of its upper bound, less `short` sat. -/
def feeSpend (cfg : Config) (short := 0) : SpendRequest :=
  let (sizeLower, sizeUpper) := feeSizes cfg.policy
  { auth := auth 1 150, pin := [7]
    hot := member [feeCoin] [out hotScript 800, out vaultScript 99150] 1
    escape := { member [feeCoin] [out escapeScript (100000 - 10 * sizeUpper + short)] 2 with sizeLower, sizeUpper } }

/-- `rate` is in sat/kvB; `none` is a failed reading. -/
def feeView (rate : Option Nat) : ChainView :=
  { chain with standaloneRate := rate, prevouts := [⟨feeCoin, some 80⟩], watched := [feeCoin] }

def feePeers (cfg : Config) : List Member :=
  (cfg.policy.members.filter (· != cfg.member)).take (cfg.policy.threshold - 1)

/-- The node armed by `t` holders and at its cutoff, asked for its Escape partial at `rate`. -/
def feeAsked (cfg : Config) (req : SpendRequest) (rate : Option Nat) : StepResult :=
  let staged := (directSpend cfg (timeEnv 100 5 (feeView (some 1000))) req).state
  let armed := (feePeers cfg).foldl (fun s m =>
    (relayAt cfg s (timeEnv 105 10) m.node (40 + m.node).toUInt8 105 req).state) staged
  let locked := (Node.step cfg armed (timeEnv 117 22 {}) .deadlineTick).state
  let id := req.escape.identity cfg req.auth.expiry
  let preWitness := (Candidate.find locked id).map (fun c => ⟨c.gen, c.checked, 1⟩)
  Node.step cfg locked (timeEnv 117 22 { feeView rate with preWitness }) (.authorizePartial id .localWitness)

def feeGranted (result : StepResult) : Bool :=
  replyIs result 200 .ok && result.state.effectJournal.rows.length == 1

/-- A peer's answer to the same Escape, signed as that peer signs it. -/
def feePartial (c : Candidate) (m : Member) : PartialMessage :=
  ⟨wallet, c.id, c.checked.txid, c.checked.userSigHash, true, 0, m.node,
    fixtureSignature m.signer (fixtureMessage c.checked.tx feeCoin 0)⟩

/-- What the backend says of the exact bytes on their own. A fee delta that its operator set can make
this disagree with the signed fee, in either direction. -/
inductive CoreSays where
  | accepted | feeRefused | refused
  deriving DecidableEq, BEq

/-- The handoff of the Escape finalized at `size` from this node's partial and those of `peers`, or of
the first peers that complete the quorum, with Core's verdict `says` and the requirement `rate`. -/
def feeHandoff (cfg : Config) (rate size : Nat) (says : CoreSays) (peers : List PartialMessage := []) : List Handoff :=
  let req := feeSpend cfg
  let id := req.escape.identity cfg req.auth.expiry
  let asked := (feeAsked cfg req none).state
  match Candidate.find asked id with
  | none => []
  | some c =>
    let sent := if peers.isEmpty then (feePeers cfg).map (feePartial c) else peers
    let full := sent.foldl (fun s msg =>
      (Node.step cfg s (timeEnv 118 23)
        (.receivePartial (channelHeader msg.signer (60 + msg.signer).toUInt8 118) msg)).state) asked
    let finalEvidence := ((Candidate.find full id).bind (full.finalize cfg)).map (fun tx =>
      ⟨1, tx, size, true, says == .accepted, says == .feeRefused, true⟩)
    let view := { feeView (some rate) with
      finalEvidence, preWitness := some ⟨c.gen, c.checked, 1⟩
      operator := some ⟨wallet, 70, c.checked.txid, .loopback, true, true⟩ }
    let proposed := (Node.step cfg full (timeEnv 122 27 view) (.proposeAssemble id)).state
    let sent := Node.step cfg proposed (timeEnv 122 27 view) (.handoffEffect proposed.effectJournal.cursor)
    sent.state.effectJournal.handoffs.map Prod.snd

/-- `DUR-37`: with the table or without it, the partial leaves at the sealed floor whatever the
requirement is, also with no reading of it. One satoshi under that floor it does not. -/
def floorFeeGranted : Bool :=
  [false, true].all fun largest => [false, true].all fun operator =>
    let cfg := feeConfig largest operator
    let short := feeAsked cfg (feeSpend cfg 1) (some 10000)
    [none, some 20000].all (fun rate => feeGranted (feeAsked cfg (feeSpend cfg) rate)) &&
      short.obs.body == .reply (.error .evidence) && short.state.effectJournal.rows.isEmpty

/-- `DUR-37`, `MAN-42`: at twice the Escape's rate, node 2 without the table grants its partial. With
that one partial node 1, which holds the table, exports the parent. Without the table node 1 finalizes
the same quorum and nothing leaves it. -/
def peerExportsForAll : Bool :=
  let without := feeConfig false false true
  let granted := feeAsked without (feeSpend without) (some 20000)
  let peers := granted.state.effectJournal.rows.map PartialRow.message
  let handoff (operator : Bool) :=
    let cfg := feeConfig false operator
    feeHandoff cfg 20000 (feeSizes cfg.policy).2 .feeRefused peers
  feeGranted granted && peers.map PartialMessage.signer == [2] &&
    handoff true == [.exportParent 70] && (handoff false).isEmpty

/-- `DUR-37`, `WTC-15`: one sat/kvB above the Escape's rate its fee is above the requirement at the lower
size and a fraction of a satoshi below it at the upper one. Core's acceptance broadcasts on either side.
Its refusal for the fee exports below the requirement and delivers nothing above it, and a refusal for
another reason delivers nothing. The two sizes stand for two witnesses: the model reads a size and
derives none from the signatures. -/
def deliveryDecided : Bool :=
  [false, true].all fun largest =>
    let cfg := feeConfig largest true
    let (lower, upper) := feeSizes cfg.policy
    let handoff := feeHandoff cfg 10001
    handoff lower .accepted == [.broadcast] && handoff upper .accepted == [.broadcast] &&
      handoff upper .feeRefused == [.exportParent 70] &&
      (handoff lower .feeRefused).isEmpty && (handoff upper .refused).isEmpty

end S25.Exhibits
