import Node.S25State
import Node.Backend
import Verifier.CoreTransaction

namespace Node.S25Assembly

open S25 Verifier

/-- The normal branch on every input: an empty item, the quorum signatures in
    descriptor order, the user signature, the branch selector and the witness script.
    Write them directly into the one buffer owned by the caller. -/
def witnessed (tx : Finalized) : ByteArray := Id.run do
  let unsigned := CoreTransaction.unsignedBytes tx.member.tx
  let stacks := (tx.member.inputFacts.zip (tx.witnesses.zip tx.userWitnesses)).map fun (fact, row, user) =>
    [] :: row.map Share.signature ++ [user, [1], fact.witnessScript]
  let framed := stacks.map fun stack =>
    (Encoding.compactSize stack.length, stack.map fun bytes => (Encoding.compactSize bytes.length, bytes))
  let witnessSize := framed.foldl (fun size (count, items) =>
    items.foldl (fun size (length, bytes) => size + length.size + bytes.length) (size + count.size)) 0
  let mut out := unsigned.copySlice 0 (Secret.buffer (unsigned.size + 2 + witnessSize)) 0 4
  out := Secret.put out 5 1
  out := unsigned.copySlice 4 out 6 (unsigned.size - 8)
  let mut offset := unsigned.size - 2
  for (count, items) in framed do
    out := count.copySlice 0 out offset count.size
    offset := offset + count.size
    for (length, bytes) in items do
      out := length.copySlice 0 out offset length.size
      offset := offset + length.size
      for byte in bytes do
        out := Secret.put out offset byte
        offset := offset + 1
  return unsigned.copySlice (unsigned.size - 4) out offset 4

/-- Policy virtual size of the finalized bytes. -/
def virtualSize (tx : Finalized) (bytes : ByteArray) : Nat :=
  ((CoreTransaction.unsignedBytes tx.member.tx).size * 3 + bytes.size + 3) / 4

/-- The exact signed parent and the verified facts an escape operator needs to
    build its child. -/
structure ExportedParent where
  bytes : ByteArray
  txid : Digest
  size : Nat
  fee : Nat
  outputs : List (Nat × Nat)

/-- Standalone mempool verdict on exact bytes. Only a fee shortfall can make a
    parent a CPFP export; any other rejection supplies no evidence. -/
inductive Acceptance where
  | accepted | belowFee | refused
  deriving DecidableEq, BEq, Repr

/-- One opened escape-operator session: the record the core checks, and the only way to
    hand a parent to the listener that proved it. -/
structure Operator where
  session : OperatorSession
  exportParent : ExportedParent → Http.WriteFence → IO BackendResult
  close : BaseIO Unit

structure Port where
  /-- `testmempoolaccept` on the exact bytes at the checked tip. -/
  accepts : Digest → ByteArray → IO (Option Acceptance)
  /-- `WTC-15`'s standalone relay requirement in sat/kvB, or nothing after a failed reading. -/
  requirement : IO (Option Nat)
  /-- `sendrawtransaction` whose socket write the fence starts. -/
  submit : ByteArray → Http.WriteFence → IO BackendResult
  /-- Opens a fresh session for one parent txid. It sends no transaction bytes. -/
  openOperator : Digest → IO (Option Operator)

/-- Current checks on the exact finalized bytes. Unknown acceptance is no evidence. `DUR-37`: the fee is
    below the requirement only when Core refuses it and it falls short at this exact size. -/
def evidence (cfg : S25.Config) (view : ChainView) (exact : Finalized) (size : Nat)
    (verdict : Option Acceptance) : Option FinalEvidence := do
  let verdict ← verdict
  let below := verdict == .belowFee && view.standaloneRate.any (fun rate => exact.member.fee < S25.relayFee rate size)
  let spendable := exact.member.tx.outputs.any (fun o =>
    cfg.policy.escapeScripts.contains o.script && S25.dustThresholdAt cfg.policy.dustRelay o.script ≤ o.amount)
  return ⟨view.stamp, exact, size, exact.quorumOk cfg, verdict == .accepted, below, spendable⟩

/-- A session is opened only for an eligible Escape that Core refused for its fee, whose fee is below the
    requirement, and only past the local horizon. Nothing else contacts the escape operator. The backend
    can take its time over the requirement, so the candidate is checked again after that reading. -/
def operatorFor (shared : S25State.Shared) (worker : Locks.Section) (port : Port) (exact : Finalized) (size : Nat) :
    IO (Option Operator) := do
  let due := do
    let (state, env) ← shared.timedSnapshot worker
    return shared.config.policy.escapeOperator.isSome && state.pastHorizon shared.config env.nowEff &&
      (Candidate.find state exact.member.commitId).any fun c =>
        c.role == .escape && c.eligible shared.config state env (checkHold := false)
  unless ← due do return none
  unless (← port.requirement).any (fun rate => exact.member.fee < S25.relayFee rate size) do return none
  unless ← due do return none
  port.openOperator exact.member.txid

private def verdict (port : Port) (stamp : Digest) (exact : Finalized) : IO (Nat × Option Acceptance) :=
  Secret.withBytes (witnessed exact) fun bytes =>
    return (virtualSize exact bytes, ← port.accepts stamp bytes)

/-- Current evidence on the exact bytes for one authority step (`DUR-29`). Core's verdict comes first,
    then, for an eligible below-floor Escape, a fresh session, the verdict again and the fee requirement
    once more. `renew` comes last: it reads the pinned observations again, and gives nothing when one of
    them changed. -/
private def withEvidence (shared : S25State.Shared) (worker : Locks.Section) (port : Port) (exact : Finalized)
    (view : ChainView) (renew : IO (Option ChainView))
    (use : ChainView → Option Operator → IO (Option α)) : IO (Option α) := do
  let (size, accepted) ← verdict port view.stamp exact
  if accepted.isNone then return none
  let operator ← if accepted == some .belowFee then operatorFor shared worker port exact size else pure none
  try
    let accepted ← if operator.isSome then Prod.snd <$> verdict port view.stamp exact else pure accepted
    let standaloneRate ← if operator.isSome && accepted == some .belowFee then port.requirement else pure none
    let some fresh ← renew | return none
    let fresh := { fresh with standaloneRate }
    let some final := evidence shared.config fresh exact size accepted | return none
    use { fresh with finalEvidence := some final, operator := operator.map (·.session) } operator
  finally
    if let some session := operator then session.close

/-- Finalize on a snapshot from `t` eligible witnesses, check the exact bytes and
    record an immutable proposal. A remote-only quorum needs no local witness.
    Otherwise the withheld local witness first goes through the local-witness
    partial authorization, so its journal row exists before it is eligible. -/
def propose (shared : S25State.Shared) (worker : Locks.Section) (port : Port)
    (member : Digest) (view : ChainView) (valid : NodeState → Bool := fun _ => true)
    (renew : IO (Option ChainView) := pure (some view)) : IO (Option Nat) := do
  let state ← shared.snapshot worker
  let some c := Candidate.find state member | return none
  let exact ← match state.finalize shared.config c with
    | some exact => pure (some exact)
    | none => do
      -- Remote shares alone fall short of the quorum on some input.
      let some view ← renew | return none
      let _ ← shared.authorizePartial worker member .localWitness view valid
      let state ← shared.snapshot worker
      pure ((Candidate.find state member).bind (state.finalize shared.config))
  let some exact := exact | return none
  withEvidence shared worker port exact view renew fun view _ =>
    shared.proposeAssemble worker member view valid

/-- The owned payload copy is wiped when the attempt returns, whether or not
    the fence let it reach the socket. -/
def deliver (cfg : S25.Config) (port : Port) (operator : Option Operator) (kind : Handoff) (tx : Finalized)
    (fence : Http.WriteFence) : IO BackendResult :=
  Secret.withBytes (witnessed tx) fun bytes =>
    match kind, operator with
    | .broadcast, _ => port.submit bytes fence
    | .exportParent _, some operator =>
      let outputs := tx.member.tx.outputs.zipIdx.filterMap fun (o, index) =>
        if cfg.policy.escapeScripts.contains o.script && S25.dustThresholdAt cfg.policy.dustRelay o.script ≤ o.amount then some (index, o.amount)
        else none
      operator.exportParent
        ⟨bytes, tx.member.txid, virtualSize tx bytes, tx.member.fee, outputs⟩ fence
    | .exportParent _, none => pure .unknown

/-- Fresh checks on the proposal's exact bytes and a fresh operator session, then one
    fenced attempt. A retry of the same proposal is a new attempt under current evidence. -/
def handoff (shared : S25State.Shared) (worker : Locks.Section) (port : Port) (id : Nat)
    (view : ChainView) (valid : NodeState → Bool := fun _ => true)
    (renew : IO (Option ChainView) := pure (some view)) : IO (Option BackendResult) := do
  let state ← shared.snapshot worker
  let some proposal := state.effectJournal.proposals.find? (·.id == id) | return none
  withEvidence shared worker port proposal.evidence.exact view renew fun view operator =>
    shared.handoffEffect worker id view (deliver shared.config port operator) valid

/-- Bitcoin Core: preflight on the plain client, submission through a client whose
    writes go through the node's poison guard. -/
def acceptance (client : Rpc.Client) (stamp : Digest) (bytes : ByteArray) : Http.Call Acceptance := do
  let raw ← liftExcept (Backend.parseRaw bytes (keepStacks := false))
  let before ← Backend.tip client
  unless before.hash == stamp do throw .stale
  -- A preflight check submits nothing, so it needs no fence.
  let [row] ← liftExcept (BackendJson.array (← Rpc.callTx client raw.bytes true .allow)) | throw .malformed
  unless (← Backend.tip client) == before do throw .stale
  unless (← liftExcept (BackendJson.field row "txid" >>= BackendJson.hash)) == raw.id do throw .malformed
  if ← liftExcept (BackendJson.field row "allowed" >>= BackendJson.bool) then return .accepted
  match ← liftExcept (BackendJson.field row "reject-reason" >>= BackendJson.str) with
  | "min relay fee not met" | "mempool min fee not met" => return .belowFee
  | _ => return .refused

/-- The larger of Core's two relay floors, in whole sat/kvB as Core states them. -/
def standaloneRate (client : Rpc.Client) : Http.Call Nat := do
  let info ← Rpc.call client "getmempoolinfo"
  let pool ← liftExcept (BackendJson.field info "mempoolminfee" >>= BackendJson.amount)
  let relay ← liftExcept (BackendJson.field info "minrelaytxfee" >>= BackendJson.amount)
  return max pool relay

def core (client linked : Rpc.Client)
    (openOperator : Digest → IO (Option Operator)) : Port where
  accepts stamp bytes := return (← (acceptance client stamp bytes).run).toOption
  requirement := return (← (standaloneRate client).run).toOption
  submit bytes fence := do
    match ← (Backend.send linked bytes fence).run with
    | .ok _ => return .broadcast
    | .error (.rpc _) => return .refused
    | .error _ => return .unknown
  openOperator

/-- The node's port: submissions go through links of its own poison guard. -/
def guarded (shared : S25State.Shared) (client : Rpc.Client) (endpoint auth : String)
    (openOperator : Digest → IO (Option Operator)) : Port :=
  core client (Rpc.linkedCore endpoint auth shared.link) openOperator

/-- The guardian's retained credential is copied from locked memory for each guarded write. -/
def guardedLocked (shared : S25State.Shared) (client : Rpc.Client) (endpoint : String) (auth : Secret.Locked)
    (openOperator : Digest → IO (Option Operator)) : Port :=
  let post := fun path payload limit millis fence =>
    Http.postBackend endpoint path (liftM auth.forExchange) payload limit millis fence shared.link
  let linked := { client with post }
  core client linked openOperator

end Node.S25Assembly
