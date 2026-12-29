import Std.Data.HashSet
import S25Core.Transaction
import Verifier.DestinationScan
import Verifier.Payee
import Verifier.Psbt
import Verifier.Request
import Verifier.Sighash

namespace Verifier

/-- `POL-6`'s refusal codes reachable from the static member checks. -/
inductive PolicyCode where
  | PSBT_INCONSISTENT | UNKNOWN_INPUT | DEST_NOT_ALLOWED | CHANGE_NOT_DERIVABLE
  | HOT_BUDGET_EXCEEDED | FEE_EXCEEDS_CAP
  deriving BEq, Repr

/-- `POL-6`'s check order, rows 1 to 5. -/
inductive PolicyCheck where
  | psbtConsistency | inputOwnership | destinations | hotBudget | feeCap
  deriving BEq, Repr

inductive RefreshError where
  | base64
  | psbt (reason : Psbt.Error)
  | signedInput | duplicateOutpoint | sighashType | missingNonWitnessUtxo | nonWitnessUtxo
  | missingWitnessUtxo | witnessUtxoFraming | witnessScript | overspend
  | vaultScript | destinationScript (reason : DestinationScript.Error) | transactionClass
  | policy (code : PolicyCode) (check : PolicyCheck)
  deriving Repr

private def policyCheckName (code : PolicyCode) : PolicyCheck → String
  | .psbtConsistency => "psbt_consistency"
  | .inputOwnership => "input_ownership"
  | .destinations => if code matches .CHANGE_NOT_DERIVABLE then "verified_change" else "destination_allowlist"
  | .hotBudget => "hot_budget"
  | .feeCap => "fee_cap"

def RefreshError.code (reason : RefreshError) (checkPrefix : String := "") : String :=
  match reason with
  | .base64 => "base64"
  | .psbt reason => reason.code
  | .signedInput => "signed-input"
  | .duplicateOutpoint => "duplicate-outpoint"
  | .sighashType => "sighash-type"
  | .missingNonWitnessUtxo => "missing-non-witness-utxo"
  | .nonWitnessUtxo => "non-witness-utxo"
  | .missingWitnessUtxo => "missing-witness-utxo"
  | .witnessUtxoFraming => "witness-utxo-framing"
  | .witnessScript => "witness-script"
  | .overspend => "overspend"
  | .vaultScript => "vault-script"
  | .destinationScript _ => "destination-script"
  | .transactionClass => "PSBT_INCONSISTENT:" ++ checkPrefix ++ "transaction_class"
  | .policy code check =>
    let name := ((reprStr code).splitOn ".").getLast?.getD ""
    name ++ ":" ++ checkPrefix ++ policyCheckName code check

inductive SpendRule where
  | selfPair | escapePair | spendClass | escapeClass | inputSet | sequence
  deriving BEq, Repr

inductive ValidationRefusal where
  | vault (reason : Refusal)
  | request (reason : RequestError)
  | refresh (reason : RefreshError)
  | spend (reason : RefreshError)
  | escape (reason : RefreshError)
  | refreshClass
  | spendRule (rule : SpendRule)
  | spendLockTime | spendVersion | escapeLockTime | escapeVersion
  deriving Repr

def ValidationRefusal.code : ValidationRefusal → String
  | .vault reason => "vault:" ++ reason.code
  | .request reason => "request:" ++ reason.code
  | .refresh reason => "stage-2:refresh:" ++ reason.code
  | .spend reason => "stage-2:spend:" ++ reason.code
  | .escape reason => "stage-2:escape:" ++ reason.code "escape:"
  | .refreshClass => "stage-3:refresh:PSBT_INCONSISTENT:transaction_class"
  | .spendRule rule => "stage-3:" ++ match rule with
    | .selfPair => "group:self-pair"
    | .escapePair => "group:escape-pair"
    | .spendClass => "spend:PSBT_INCONSISTENT:transaction_class"
    | .escapeClass => "escape:PSBT_INCONSISTENT:escape:transaction_class"
    | .inputSet => "group:input-set"
    | .sequence => "escape:sequence"
  | .spendLockTime => "stage-5:spend:locktime"
  | .spendVersion => "stage-5:spend:version"
  | .escapeLockTime => "stage-5:escape:locktime"
  | .escapeVersion => "stage-5:escape:version"

def ValidationRefusal.explanation : ValidationRefusal → String
  | .vault _ => "The public ceremony artifacts could not be verified."
  | .request _ => "The signing request could not be read or matched to the sealed vault."
  | .refreshClass | .refresh .transactionClass | .refresh (.policy .PSBT_INCONSISTENT _) |
    .spend .transactionClass | .spend (.policy .PSBT_INCONSISTENT _) |
    .escape .transactionClass | .escape (.policy .PSBT_INCONSISTENT _) =>
    "The transaction is inconsistent with the validation rules."
  | .spendRule .selfPair => "The spend and Escape must be different unsigned transactions."
  | .spendRule .escapePair => "The spend and Escape cannot both pay only the escape destination."
  | .spendRule .spendClass => "The transaction is inconsistent with the validation rules. The spend must be hot-class."
  | .spendRule .escapeClass => "The transaction is inconsistent with the validation rules. The Escape must be escape-class."
  | .spendRule .inputSet => "The spend and Escape must spend the same non-empty set of outpoints."
  | .spendRule .sequence => "Every Escape input must have nSequence 0xfffffffd."
  | .spendLockTime => "The spend must have zero nLockTime."
  | .spendVersion => "The spend must use transaction version 2."
  | .escapeLockTime => "The Escape must have zero nLockTime."
  | .escapeVersion => "The Escape must use transaction version 2."
  | .refresh _ => "The refresh transaction failed validation against the sealed vault."
  | .spend _ => "The spend transaction failed validation against the sealed vault."
  | .escape _ => "The Escape transaction failed validation against the sealed vault."

structure ValidatedGroup where
  display : String
  digests : Array ByteArray

private def push (payload : List Nat) : List Nat := payload.length :: payload

/-- `CHN-1`: the vault witness script, normal branch first. -/
def witnessScript (user : List Nat) (t : Nat) (nodes : List (List Nat)) (lock : Nat)
    (recovery : List (List Nat)) : List Nat :=
  [0x63] ++ push user ++ [0xad, 0x50 + t] ++ nodes.flatMap push ++ [0x50 + nodes.length, 0xae] ++
  [0x67] ++ push [lock % 256, lock / 256 % 256, lock / 65536 % 256] ++ [0xb2, 0x69, 0x52] ++
  recovery.flatMap push ++ [0x53, 0xae, 0x68]

def decodeTemplate (template : VaultTemplate) : Option ByteArray := do
  let key := fun text => (hexDecode text).map (·.data.toList.map UInt8.toNat)
  let user ← key template.userKey
  let nodes ← template.nodeKeys.mapM key
  let recovery ← template.recoveryKeys.mapM key
  checkedBytes (witnessScript user template.threshold nodes template.recoveryTimelock recovery)

/-- Whether an input may lack its full previous transaction. A signer never takes one without it
    (`CHN-22`). `spend submit` and `freeze` do, since the signer checked it (`OPR-45`). -/
inductive Parents where
  | required
  | optional
  deriving BEq

/-- The output a full previous transaction gives an input: it hashes to the input's txid, and the
    input's vout is in bounds. -/
def parentOutput (input : TxInput) (parent : ByteArray) : Option TxOutput := do
  let (tx, id, _) ← (Transaction.parseWithWitness parent (keepStacks := false)).toOption
  guard (id == input.txid)
  tx.outputs[input.vout]?

/-- `CHN-22` and `OPR-24`: each input's `witness_utxo` equals the output of its full previous
    transaction. One that is present is checked under either rule. -/
def checkPrevouts (parents : Parents) (psbt : Psbt.Decoded) : Except RefreshError (Array TxOutput) :=
  (psbt.tx.inputs.zip psbt.inputs).mapM fun (input, fields) => do
    if parents == .required && fields.parent.isNone then throw .missingNonWitnessUtxo
    let proved ← fields.parent.mapM fun parent =>
      match parentOutput input parent with
      | some output => pure output
      | none => throw RefreshError.nonWitnessUtxo
    let some bytes := fields.witnessUtxo | throw RefreshError.missingWitnessUtxo
    let claimed ← (Binary.exact Transaction.output bytes).mapError (fun _ => RefreshError.witnessUtxoFraming)
    unless proved.all (· == claimed) do throw .nonWitnessUtxo
    return claimed

private abbrev Outpoints := Std.HashSet (ByteArray × Nat)

private def checkMember (parents : Parents) (psbt : Psbt.Decoded) (scriptCode : ByteArray) :
    Except RefreshError (Array TxOutput × Outpoints) := do
  let tx := psbt.tx
  if tx.inputs.any (fun input => !input.scriptSig.isEmpty) then throw .signedInput
  let mut outpoints : Outpoints := {}
  for input in tx.inputs do
    let point := (input.txid, input.vout)
    if outpoints.contains point then throw .duplicateOutpoint
    outpoints := outpoints.insert point
  unless psbt.inputs.all (·.sighash == some 1) do throw .sighashType
  let claimed ← checkPrevouts parents psbt
  unless psbt.inputs.all (fun input => input.witnessScript.all (· == scriptCode)) do throw .witnessScript
  let totalIn : Nat := claimed.foldl (fun sum output => sum + output.amount) 0
  let totalOut : Nat := tx.outputs.foldl (fun sum output => sum + output.amount) 0
  if totalOut > totalIn then throw .overspend
  return (claimed, outpoints)

def destinationDescriptors (vault : LiveVault) :
    Except DestinationScript.Error (DestinationScan.Descriptor × Array DestinationScan.Descriptor) := do
  let escape ← DestinationScan.Descriptor.parse vault.escapeDescriptor
  let hot ← (vault.allowlist.filter (· != vault.escapeDescriptor)).mapM DestinationScan.Descriptor.parse
  return (escape, hot)

/-- `CHN-30`: vault change is excluded from the class decision. -/
def classify (kinds : List DestinationScan.Kind) : Option S25.Role :=
  let targets := kinds.filter (· != .vault)
  if targets.isEmpty then some .refresh
  else if targets.all (· == .escape) then some .escape
  else if targets.all (· == .hot) then some .hot
  else none

/-- `POL-11`: every output other than vault change and escape outputs counts, saturating. -/
def hotOutflow (outputs : List (DestinationScan.Kind × Nat)) : Nat :=
  outputs.foldr (fun (kind, value) total =>
    if kind == .vault || kind == .escape then total else min (value + total) (2^64 - 1)) 0

/-- `CHN-34`'s `W_N`: the heaviest witness of one Normal-path input. -/
def maximumWitness (template : VaultTemplate) : Nat :=
  73 * template.threshold + 34 * template.nodeKeys.length + 232

/-- `CHN-34`'s `L`: the lightest witness of one Normal-path input, with the shortest user signature too. -/
def minimumWitness (template : VaultTemplate) : Nat :=
  10 * template.threshold + 9 + 34 * template.nodeKeys.length + 160

/-- `CHN-34`: the virtual size of a vault transaction once every input has a witness of `witness` weight
    units. An empty scriptSig takes one byte of the legacy serialization. -/
def finalizedVsize (witness inputs : Nat) (outputs : List ByteArray) : Nat :=
  let outputBytes := outputs.foldl (fun size script =>
    size + 8 + S25.compactSizeLength script.size + script.size) 0
  let base := 8 + S25.compactSizeLength inputs + 41 * inputs + S25.compactSizeLength outputs.length + outputBytes
  (4 * base + 2 + inputs * witness + 3) / 4

/-- The most virtual bytes a vault transaction may take (`CHN-34`). -/
def maximumVsize : Nat := 100000

/-- `POL-6`: run the checks in order and return the first failure, then the
    `CHN-30` vault-output count and class. -/
private def checkPolicy (vault : LiveVault) (vaultScript : ByteArray) (psbt : Psbt.Decoded)
    (claimed : Array TxOutput) : Except RefreshError S25.Role := do
  let tx := psbt.tx
  if tx.inputs.isEmpty || tx.outputs.isEmpty || psbt.outputs.size != tx.outputs.size ||
      claimed.size != tx.inputs.size then
    throw (.policy .PSBT_INCONSISTENT .psbtConsistency)
  if claimed.any (·.script != vaultScript) then throw (.policy .UNKNOWN_INPUT .inputOwnership)
  let kinds ← (do
    let (escape, hot) ← destinationDescriptors vault
    DestinationScan.kinds vaultScript escape hot vault.maxDerivationIndex (tx.outputs.map (·.script))
    : Except DestinationScript.Error _).mapError .destinationScript
  if let some index := kinds.findIdx? (· == .unknown) then
    if (psbt.outputs[index]?.map (·.hasDerivation)).getD false then
      throw (.policy .CHANGE_NOT_DERIVABLE .destinations)
    throw (.policy .DEST_NOT_ALLOWED .destinations)
  let totalIn : Nat := claimed.foldl (fun sum output => sum + output.amount) 0
  let totalOut : Nat := tx.outputs.foldl (fun sum output => sum + output.amount) 0
  if totalIn < totalOut then throw (.policy .PSBT_INCONSISTENT .psbtConsistency)
  if (totalIn - totalOut) * 100 > 10 * totalIn then throw (.policy .FEE_EXCEEDS_CAP .feeCap)
  -- `POL-11`: a Hot member is charged its fee too. Refresh and the Escape are not charged.
  let outflow := hotOutflow (kinds.zip (tx.outputs.toList.map (·.amount)))
  if kinds.contains .hot && !kinds.contains .escape && outflow + (totalIn - totalOut) > vault.hotMaxPerTx then
    throw (.policy .HOT_BUDGET_EXCEEDED .hotBudget)
  -- `SPN-26`, after policy evaluation: `CHN-19`'s dust threshold for each output's own script type.
  if tx.outputs.any (fun output => !S25.aboveDust S25.dustRelayFee ⟨output.script.data.toList, output.amount⟩) then
    throw (.policy .PSBT_INCONSISTENT .psbtConsistency)
  if finalizedVsize (maximumWitness vault.template) tx.inputs.size (tx.outputs.toList.map (·.script)) > maximumVsize then
    throw (.policy .PSBT_INCONSISTENT .psbtConsistency)
  unless (kinds.filter (· == .vault)).length ≤ tx.inputs.size do throw .transactionClass
  let some role := classify kinds | throw .transactionClass
  return role

private def displayHeader (vault : LiveVault) : String :=
  s!"vault {hexEncode vault.walletId} authorization (caller hint; the sealed state is authority)\n"

private def displayMember (label : String) (vault : LiveVault) (tx : Transaction)
    (vaultScript : ByteArray) (fee : Nat) : String := Id.run do
  let outflow := tx.outputs.foldl (fun sum output =>
    sum + if output.script == vaultScript then 0 else output.amount) 0
  let mut display :=
    s!"{label}: {fee} sat fee, {outflow} sat leaving the vault, {tx.inputs.size} input(s)\n"
  for (output, i) in tx.outputs.zipIdx do
    let payee := renderPayee vault.network output.script
    let change := if output.script == vaultScript then " (vault change)" else ""
    display := display ++ s!"  output {i}: {output.amount} sat to {payee}{change}\n"
  return display

private structure CheckedMember where
  psbt : Psbt.Decoded
  claimed : Array TxOutput
  outpoints : Outpoints
  scriptCode : ByteArray
  vaultScript : ByteArray
  role : S25.Role

private def readMember (vault : LiveVault) (parents : Parents) (text : String) : Except RefreshError CheckedMember := do
  let some bytes := decodePsbtBase64 text | throw .base64
  let psbt ← (Psbt.parse bytes).mapError RefreshError.psbt
  let some scriptCode := decodeTemplate vault.template | throw .vaultScript
  let (claimed, outpoints) ← checkMember parents psbt scriptCode
  let vaultScript := p2wsh scriptCode
  let role ← checkPolicy vault vaultScript psbt claimed
  return ⟨psbt, claimed, outpoints, scriptCode, vaultScript, role⟩

private def CheckedMember.fee (checked : CheckedMember) : Nat :=
  checked.claimed.foldl (fun sum output => sum + output.amount) 0 -
    checked.psbt.tx.outputs.foldl (fun sum output => sum + output.amount) 0

private def CheckedMember.display (checked : CheckedMember) (label : String) (vault : LiveVault) :
    String :=
  displayMember label vault checked.psbt.tx checked.vaultScript checked.fee

private def CheckedMember.digests (checked : CheckedMember) : Array ByteArray :=
  let {psbt, claimed, scriptCode, ..} := checked
  let common := Sighash.prepare psbt.tx
  (psbt.tx.inputs.zip claimed).map fun (input, prevout) =>
    common.digest input scriptCode prevout.amount

/-- `D-V2-1`: one Escape and every Refresh use nVersion 2, nLockTime 0 and
    nSequence 0xfffffffd on every input. -/
def escapeSequence : Nat := 0xfffffffd

private def validateRefresh (vault : LiveVault) (parents : Parents) (text : String) :
    Except ValidationRefusal ValidatedGroup := do
  let checked ← (readMember vault parents text).mapError ValidationRefusal.refresh
  unless checked.role == .refresh do throw .refreshClass
  let tx := checked.psbt.tx
  unless tx.inputs.size > 0 && tx.inputs.size ≤ 24 && tx.version == 2 &&
      tx.lockTime == 0 && tx.inputs.all (·.sequence == escapeSequence) do
    throw .refreshClass
  let display := displayHeader vault ++ checked.display "vault-refresh transaction" vault
  return ⟨display, checked.digests⟩

private def checkSpendShape (spend escape : CheckedMember) : Except ValidationRefusal Unit := do
  if spend.psbt.tx == escape.psbt.tx then throw (.spendRule .selfPair)
  if spend.role == .escape && escape.role == .escape then throw (.spendRule .escapePair)
  if spend.role != .hot then throw (.spendRule .spendClass)
  if escape.role != .escape then throw (.spendRule .escapeClass)
  unless !spend.outpoints.isEmpty && spend.outpoints.size == escape.outpoints.size &&
      spend.outpoints.toArray.all escape.outpoints.contains do
    throw (.spendRule .inputSet)
  unless escape.psbt.tx.inputs.all (·.sequence == escapeSequence) do throw (.spendRule .sequence)

private def validateSpend (vault : LiveVault) (parents : Parents) (primary recovery : String) :
    Except ValidationRefusal ValidatedGroup := do
  let spend ← (readMember vault parents primary).mapError ValidationRefusal.spend
  let escape ← (readMember vault parents recovery).mapError ValidationRefusal.escape
  checkSpendShape spend escape
  unless spend.psbt.tx.lockTime == 0 do throw .spendLockTime
  unless spend.psbt.tx.version == 2 do throw .spendVersion
  unless escape.psbt.tx.lockTime == 0 do throw .escapeLockTime
  unless escape.psbt.tx.version == 2 do throw .escapeVersion
  let total := escape.claimed.foldl (fun value out => value + out.amount) 0
  let delivered := escape.psbt.tx.outputs.foldl (fun value out =>
    value + if out.script == escape.vaultScript then 0 else out.amount) 0
  unless delivered * 100 ≥ total * vault.escapeCoveragePct do throw (.escape .transactionClass)
  let display := displayHeader vault ++ spend.display "primary hot-destination transaction" vault ++
    escape.display "escape-destination transaction" vault
  return ⟨display, spend.digests ++ escape.digests⟩

/-- `OPR-23` steps 1 to 4 over the sealed vault alone. A signer keeps `parents` as it is. -/
def validateRequest (vault : LiveVault) (request : RequestArm) (parents : Parents := .required) :
    Except ValidationRefusal ValidatedGroup :=
  match request with
  | .refresh text => validateRefresh vault parents text
  | .spend primary escape => validateSpend vault parents primary escape

def validate (directory requestPath : System.FilePath) : IO (Except ValidationRefusal ValidatedGroup) := do
  match ← readArtifacts directory with
  | .error reason => return .error (.vault reason)
  | .ok vault =>
    match ← readRequest vault.walletId requestPath with
    | .error reason => return .error (.request reason)
    | .ok request => return validateRequest vault request

end Verifier
