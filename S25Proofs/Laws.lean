prelude
import S25Proofs.Invariant

namespace S25

structure Attempt where
  before : NodeState
  env : StepEnv
  action : Action

def Attempt.result (cfg : Config) (entry : Attempt) : StepResult :=
  Node.step cfg entry.before entry.env entry.action

def Effect.authorizedMember : Effect → Option CheckedTx
  | .authority row => some row.member
  | .handoff _ tx _ => some tx.member
  | _ => none

def Effect.escapeHandoff : Effect → Option Finalized
  | .handoff _ tx _ => if tx.member.txClass = .escape then some tx else none
  | _ => none

inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b l r} : R a b → ListRel R l r → ListRel R (a :: l) (b :: r)

def ordinaryPinTwin (a b : Config) : Prop :=
  a.policy = b.policy ∧ a.member = b.member ∧ a.limits = b.limits ∧
    a.crypto.commitHash = b.crypto.commitHash ∧ a.crypto.txid = b.crypto.txid ∧
    a.crypto.userSigHash = b.crypto.userSigHash ∧ a.crypto.signingMessage = b.crypto.signingMessage ∧
    a.crypto.verifyUser = b.crypto.verifyUser ∧ a.crypto.verifyShare = b.crypto.verifyShare ∧
    a.crypto.signShare = b.crypto.signShare ∧ a.crypto.checkCoordinator = b.crypto.checkCoordinator ∧
    a.crypto.carrierHash = b.crypto.carrierHash ∧
    a.crypto.signatureTag = b.crypto.signatureTag ∧ a.crypto.claimTag = b.crypto.claimTag ∧
    ∀ pin, (a.crypto.pinVerdict pin = .invalid ↔ b.crypto.pinVerdict pin = .invalid) ∧
      (a.crypto.pinVerdict pin = .normal ↔ b.crypto.pinVerdict pin = .duress)

/-- Paired enrolled roles: the same members, keys and policy, with the Normal and Duress
interpretations of every candidate PIN swapped. -/
def Law1 (a b : FederationConfig) : Prop :=
  ListRel ordinaryPinTwin a.nodes b.nodes →
    ∀ schedule : List FederationAction,
      let left := Federation.run a schedule
      let right := Federation.run b schedule
      left.crossedCutoff = false → right.crossedCutoff = false →
      left.observations = right.observations

def Law2 (cfg : Config) : Prop :=
  ∀ entry : Attempt, Reachable cfg entry.before →
    let result := entry.result cfg
    (entry.before.lockedDown = true → result.state.lockedDown = true) ∧
    (entry.before.poisoned = true → result.state.poisoned = true) ∧
    (entry.before.armed = true → result.state.armed = true ∧
      ∀ e ∈ result.effects, ∀ c ∈ e.authorizedMember, c.txClass ≠ .hot) ∧
    (entry.before.poisoned = true → result.effects = [])

def countedSigner (world : Federation) (message : Digest) (index : Nat) (signer : Digest) : Prop :=
  signer ∈ world.extractedKeys ∨ Authority.mk message index signer ∈ world.exposedAuthority

/-- A committed, locally accepted Normal holder decision bound to a pair containing `c`. -/
def HolderIntent.opensNormally (c : Candidate) (i : HolderIntent) : Bool :=
  i.committed && i.localAccepted && !i.localDuress &&
    i.boundPair.any (fun pair => pair.1 == c.id || pair.2 == c.id)

/-- At one step of `trace`, `node` holds the opened Hot candidate `c`, held no opened
candidate with the same generation and checked member before that step, records a
Normal holder decision for its pair, and is not armed. A step that arms on the pair's
duress bit is no Normal opening, whatever its own Carrier says. Every federation member
runs `Node.step`; key compromise is modeled separately by `extractedKeys`. -/
def NormalOpening (cfg : FederationConfig) (trace : List FederationAction) (node : NodeId)
    (c : Candidate) : Prop :=
  ∃ (earlier later : List FederationAction) (action : FederationAction),
    trace = earlier ++ action :: later ∧
    let old := Federation.run cfg earlier
    ∃ before ∈ old.lookup node, ∃ after ∈ (old.step cfg action).lookup node,
      c ∈ after.candidates ∧ c.role = .hot ∧ c.opened = true ∧
      (¬∃ prior ∈ before.candidates, prior.gen = c.gen ∧ prior.checked = c.checked ∧ prior.opened = true) ∧
      after.armed = false ∧ after.intents.any (HolderIntent.opensNormally c) = true

def NormalOpeningCovers (cfg : FederationConfig) (trace : List FederationAction) (crypto : Crypto)
    (tx : UnsignedTx) (facts : List InputFact) : Prop :=
  ∃ node c, NormalOpening cfg trace node c ∧
    ∃ pair ∈ facts.zipIdx, ∃ origin ∈ c.checked.inputFacts.zipIdx,
      origin.2 = pair.2 ∧ crypto.signingMessage c.checked.tx origin.1 origin.2 =
        crypto.signingMessage tx pair.1 pair.2

/-- No other transaction has a signing message of `tx` at one of the inputs of `tx`. A premise that the function
is injective on all transactions and indices would say nothing of a real one, which has one answer for every
index beyond the last input. -/
def BindsInputs (sm : UnsignedTx → InputFact → Nat → Digest) (tx : UnsignedTx) : Prop :=
  ∀ other otherFact fact idx, idx < tx.inputs.length → sm other otherFact idx = sm tx fact idx → other = tx

def Law3 (cfg : FederationConfig) : Prop :=
  ∀ (trace : List FederationAction) (tx : UnsignedTx) (facts : List InputFact) (crypto : Crypto),
    let world := Federation.run cfg trace
    0 < cfg.policy.threshold → facts ≠ [] → facts.length = tx.inputs.length →
    (cfg.policy.destinations tx).any (fun o => !cfg.policy.escape o) = true →
    (∀ localCfg ∈ cfg.nodes, localCfg.crypto.signingMessage = crypto.signingMessage) →
    BindsInputs crypto.signingMessage tx →
    ¬NormalOpeningCovers cfg trace crypto tx facts →
    (∀ pair ∈ facts.zipIdx, ¬∃ signers : List Digest,
      signers.Nodup ∧ cfg.policy.threshold ≤ signers.length ∧
        ∀ signer ∈ signers, countedSigner world (crypto.signingMessage tx pair.1 pair.2) pair.2 signer) ∧
    ∀ sent ∈ world.handoffs, ¬(sent.2.member.tx = tx ∧ sent.2.member.inputFacts = facts)

def Law4 (cfg : Config) : Prop :=
  ∀ entry : Attempt, Reachable cfg entry.before →
    ∀ e ∈ (entry.result cfg).effects, ∀ tx ∈ e.escapeHandoff,
      let checked := entry.before.retirementPass entry.env.preflight
      let env := entry.env.effective entry.before
      (∃ c ∈ entry.before.candidates,
        c.checked = tx.member ∧ c.eligible cfg checked env = true ∧
        match e with
        | .handoff kind _ _ =>
          ∃ ev, ev.exact = tx ∧ c.finalHandoff cfg checked env ev = some kind
        | _ => False) ∧
      cfg.policy.classify tx.member.tx = some .escape ∧
      checked.escapeCoverageOk cfg tx.member env.preflight = true ∧
      tx.quorumOk cfg = true ∧ tx.witnesses.length = tx.member.inputFacts.length ∧
      ∀ row ∈ tx.witnesses, (row.map Share.signer).Nodup ∧ row.length = cfg.policy.threshold

def trailingCharge (window now : Nat) (member : Digest) (r : Reservation) : Bool :=
  r.member == member && r.reservedAt ≤ now && now - r.reservedAt ≤ window

def chargedAt (world : Federation) (window : Nat) (clock : NodeId → Nat)
    (node : NodeId) (member : Digest × Nat) : Bool :=
  (world.lookup node).any (fun state => state.hotLedger.any (fun row =>
    trailingCharge window (clock node) member.1 row && row.charge == member.2))

def Law5 (cfg : FederationConfig) : Prop :=
  ∀ (trace : List FederationAction) (honest : List NodeId) (cohort : List (Digest × Nat))
    (clock : NodeId → Nat) (q : Nat),
    let world := Federation.run cfg trace
    honest.Nodup → (cohort.map Prod.fst).Nodup → 0 < q →
    (∀ id ∈ honest, cfg.policy.members.any (fun m => m.node == id) = true) →
    (∀ id ∈ cohort, q ≤ (honest.filter (fun node => chargedAt world cfg.policy.hotWindow clock node id)).length) →
    q * (cohort.map Prod.snd).sum ≤ honest.length * cfg.policy.hotMaxWindow

def Law6 (cfg : Config) : Prop :=
  ∀ entry : Attempt, Reachable cfg entry.before →
    ∀ e ∈ (entry.result cfg).effects, ∀ tx ∈ e.authorizedMember,
      tx ∈ entry.before.retainedHistory.accepted ∧ tx.userSigOk cfg = true ∧
        match e with
        | .handoff _ sent _ => sent.userWitnesses = tx.userSigs
        | _ => True

end S25
