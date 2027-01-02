import Operator.Recovery
import Operator.Ceremony

/-! The backup check: the saved public set is whole and of one generation, the cold keys in
    hand are the recovery branch's, and the escape keys in hand can spend what an Escape pays.
    Every refusal names the file and the fix. -/

namespace Operator.Backup

open Verifier
open Psbt (Coin Packet)

/-- The challenge is a Recovery-shaped transaction over a coin that does not exist: its
    outpoint is 32 fresh random bytes and its lock time is the moment it was made. A cold
    signer signs it like any Recovery, and the signatures can move nothing. -/
def challengeTx (vault : Sealed) (nonce : ByteArray) (stamp : Nat) : Run S25.UnsignedTx := do
  let tx ← need (S25.recoveryTransaction vault.lock [⟨CoreTransaction.txidNumber nonce, 0⟩]
    [⟨vault.script.data.toList, 546⟩]) "the descriptor's lock is not a relative time lock"
  return { tx with locktime := stamp }

/-- What an escape challenge is made of (`OPR-92`): the transaction, the coin its input states, the witness script, and
    each key expression of the sealed escape descriptor with its public key there. -/
private structure EscapeChallenge where
  tx : S25.UnsignedTx
  coin : Coin
  witness : ByteArray
  keys : List (DescriptorGrammar.Key × ByteArray)
  script : DescriptorGrammar.Script

/-- The path that leads a signer to an escape key, as BIP-174 writes it. -/
private def derivation (index : Nat) (key : DescriptorGrammar.Key) (path : DestinationScript.Path) : Option ByteArray := do
  let origin ← key.origin
  let steps := (origin.path.map (·.number)).toArray ++ (← path.steps key) ++
    (if key.wildcard == .none then #[] else #[index.toUInt32])
  return steps.foldl (fun bytes step => bytes ++ Encoding.le 4 step.toNat) ⟨origin.fingerprint⟩

/-- Nothing for an escape descriptor that is not `wsh`. The nonce, which takes the place of a transaction id, picks the
    address. -/
private def escapeChallenge (vault : Sealed) (nonce : ByteArray) (stamp : Nat) : Run (Option (EscapeChallenge × Psbt.Signers)) := do
  let parsed ← need (DestinationScan.Descriptor.parse vault.vault.escapeDescriptor).toOption "the escape descriptor does not parse"
  let path ← need parsed.paths[0]? "the escape descriptor has no path"
  let .wsh script := path.output | return none
  let pick := ((Psbt.reversed nonce).extract 0 4).data.foldl (fun value byte => value * 256 + byte.toNat) 0
  let index := pick % (vault.vault.maxDerivationIndex + 1)
  let .ok (some (witness, keys)) := path.witness index | throw s!"the escape descriptor has no script at index {index}"
  let fields ← need (keys.mapM fun (key, point) => return (point, ← derivation index key path)) "an escape key has no origin"
  -- A script can name a key twice, and a PSBT cannot.
  let fields := fields.foldl (fun seen field => if seen.any (·.1 == field.1) then seen else seen ++ [field]) []
  let wait := script.longestWait
  let tx : S25.UnsignedTx := {
    version := 2, locktime := stamp,
    inputs := [⟨⟨CoreTransaction.txidNumber nonce, 0⟩, if wait == 0 then 0xfffffffe else wait⟩],
    outputs := [⟨(p2wsh witness).data.toList, 546⟩] }
  return some (⟨tx, { txid := nonce, vout := 0, amount := 1000 }, witness, keys, script⟩, fields)

def challenge (vault : Sealed) (out : String) (escapeOut : Option String) : Run String := do
  if escapeOut == some out then misuse "--out and --escape-out name one file"
  if let some path := escapeOut then newFile path
  let some nonce ← Node.Secret.randomBytes 32 | throw "no randomness"
  let stamp ← Coordinator.unixNow
  let coin : Coin := { txid := nonce, vout := 0, amount := 1000, height := 0 }
  let packet ← need (Packet.build (← challengeTx vault nonce stamp) [coin] vault.witness (← vault.recoverySigners))
    "the challenge does not encode"
  let escape ← escapeOut.mapM fun path => do
    let some nonce ← Node.Secret.randomBytes 32 | throw "no randomness"
    let some (made, fields) ← escapeChallenge vault nonce stamp
      | throw "--escape-out: the escape descriptor is not wsh, and there is no challenge for it. Fix: leave it out"
    return (path, ← need (Packet.build made.tx [made.coin] made.witness fields) "the escape challenge does not encode")
  writeNew out (packet.text ++ "\n")
  let first := s!"challenge {packet.txid} made at {stamp}: two recovery keys sign {out}, then backup verify --cold-proof {out} and compare its transaction id"
  let some (path, packet) := escape | return first
  writeNew path (packet.text ++ "\n")
  return first ++ s!"\nescape challenge {packet.txid} made at {stamp}: as many escape keys as it takes to spend sign {path}, " ++
    s!"then backup verify --escape-proof {path}. Compare both proof transaction ids to the challenges above."

/-- How old a challenge is, if its age is allowed. -/
private def age (path : String) (stamp maxAge : Nat) : Run Nat := do
  let now ← Coordinator.unixNow
  unless stamp ≤ now + 300 && now ≤ stamp + maxAge do
    throw s!"{path}: the challenge is older than {maxAge} s. Fix: make a fresh one with backup challenge and sign it again"
  return now - stamp

/-- The descriptor determines the challenge script. A returned PSBT may omit that script,
    and any supplied script must match. Never take a previous transaction from the proof. -/
private def proofDigest (packet : Packet) (witness : ByteArray) : Option ByteArray := do
  let entry ← packet.tx.inputs[0]?
  let output ← packet.utxo 0
  let fields ← packet.inputs[0]?
  guard (output.amount == 1000 && output.script == p2wsh witness && !fields.any (·.type == 0))
  let supplied := fields.filter (·.type == 5)
  guard (supplied.isEmpty || (supplied.size == 1 &&
    supplied.all (fun field => field.keyData.isEmpty && field.value == witness)))
  return (Sighash.prepare packet.tx).digest entry witness output.amount

private def signedProof (packet : Packet) (key digest : ByteArray) : BaseIO Bool := do
  let some signature := packet.signature 0 key | return false
  return (← Node.Secret.verifySignature key signature digest) matches .valid

private def coldProof (vault : Sealed) (path : String) (maxAge : Nat) : Run String := do
  let packet ← Packet.read path
  let tx := CoreTransaction.unpack packet.tx
  let input ← need packet.tx.inputs[0]? s!"{path}: not a cold-key challenge. Fix: make one with backup challenge"
  unless tx == (← challengeTx vault input.txid tx.locktime) do
    throw s!"{path}: not a cold-key challenge of this vault. Fix: make one with backup challenge for this sealed set"
  let digest ← need (proofDigest packet vault.witness)
    s!"{path}: its input states another coin or script than a challenge. Fix: make one with backup challenge for this sealed set"
  let age ← age path tx.locktime maxAge
  let mut signers := []
  for (key, position) in vault.vault.template.recoveryKeys.zipIdx do
    if ← signedProof packet (← hexBytes key 33 "recovery key") digest then signers := signers ++ [position]
  unless signers.length ≥ 2 do
    throw (s!"{path}: {signers.length} of the recovery branch's three keys signed the challenge; two must. " ++
      "Fix: the cold keys in hand are not this vault's recovery keys, or one did not sign: find the right backups before relying on Recovery")
  return s!"ok: recovery keys at positions {signers} signed a challenge made {age} s ago, cold proof transaction id {packet.txid}"

/-- The keys that signed an escape challenge of this vault can together spend what an Escape pays. -/
private def escapeProof (vault : Sealed) (path : String) (maxAge : Nat) : Run String := do
  let packet ← Packet.read path
  let tx := CoreTransaction.unpack packet.tx
  let fresh := "Fix: make one with backup challenge --escape-out for this sealed set"
  let input ← need packet.tx.inputs[0]? s!"{path}: not an escape challenge. {fresh}"
  let some (made, _) ← escapeChallenge vault input.txid tx.locktime
    | throw "--escape-proof: the escape descriptor is not wsh. Fix: leave it out"
  unless tx == made.tx do throw s!"{path}: not an escape challenge of this vault. {fresh}"
  let digest ← need (proofDigest packet made.witness)
    s!"{path}: its input states another coin or script than an escape challenge. {fresh}"
  let age ← age path tx.locktime maxAge
  let mut signers := []
  for (key, point) in made.keys do
    if ← signedProof packet point digest then signers := signers ++ [key]
  let names := ", ".intercalate (signers.filterMap fun key => key.origin.map (hexEncode ⟨·.fingerprint⟩)).eraseDups
  unless !signers.isEmpty && made.script.opens (fun key => signers.any (·.spelling == key.spelling)) (· matches .older _ | .after _) do
    throw (s!"{path}: the escape keys that signed the challenge are [{names}], and they cannot spend from the escape wallet. " ++
      "Fix: get the missing signature. If a key did sign, it is not one of the sealed escape descriptor: find the right one before relying on it")
  return s!"ok: the escape keys [{names}] signed a challenge made {age} s ago, and together they can spend once the wallet's lock has passed, escape proof transaction id {packet.txid}"

private def sha (bytes : ByteArray) : String := hexEncode (sha256 bytes)

/-- The offline part: files against the index, the index against the manifest, the set
    against the verifier's reader. -/
def publicSet (directory : String) (expected : Option String) : Run (Sealed × List String) := do
  let indexName := "backup-index.json"
  let indexBytes ← readRegular s!"{directory}/{indexName}" indexName
    s!"{indexName}: missing. Fix: copy the whole sealed folder again; the index is written by setup"
    s!"{indexName}: not a regular file. Fix: copy the whole sealed folder again"
  let index ← Json.parse (← need (String.fromUTF8? indexBytes) s!"{indexName} is not UTF-8 text") indexName
  let .object top := index | throw s!"{indexName}: it is not a JSON object. Fix: copy the sealed folder again"
  for (member, _) in top do
    unless member == "generation" || member == "files" do
      throw s!"{indexName}: it has the member {member}; MAN-33 allows only generation and files. Fix: copy the sealed folder again"
  let generation ← Json.str index "generation"
  let (some (.object listed)) := Json.field index "files" | throw s!"{indexName}: lists no files. Fix: copy the sealed folder again"
  let again := s!"Fix: restore it from another copy of generation {generation}"
  for name in Ceremony.artifactNames do
    unless listed.any (·.1 == name) do throw s!"{indexName}: does not list {name}. {again}"
  let policyName := Artifact.walletPolicy.filename
  let mut configuration := ByteArray.empty
  for (name, digest) in listed.toList do
    if name.contains '/' || begins name "." then throw s!"{indexName}: lists the unsafe name {name}. {again}"
    unless (Ceremony.artifactNames ++ [policyName]).contains name do
      throw s!"{indexName}: lists {name}, which is no other file of the sealed set. {again}"
    let bytes ← readRegular s!"{directory}/{name}" name s!"{name}: missing from the backup. {again}"
      s!"{name}: not a regular file. {again}"
    unless Json.text digest == some (sha bytes) do
      throw s!"{name}: altered or truncated: its SHA-256 is not the one {indexName} records. {again}"
    if name == "configuration.toml" then configuration := bytes
  for entry in ← attempt (System.FilePath.readDir directory) s!"cannot list {directory}" do
    unless entry.fileName == indexName || listed.any (·.1 == entry.fileName) do
      throw s!"{entry.fileName}: not part of the sealed set. Fix: keep only the sealed files in the backup folder"
  let vault ← try Sealed.load directory catch reason =>
    throw s!"manifest.json: {reason}. Fix: restore every file from one generation"
  let hash := hexEncode vault.vault.manifestHash
  unless generation == hash do
    throw s!"{indexName}: it records generation {generation}, but the manifest hashes to {hash}: two generations are mixed. Fix: restore every file from one generation"
  if let some expected := expected then
    unless expected == hash do
      throw s!"manifest.json: this backup is generation {hash}, not the expected {expected}. Fix: find the backup of the vault that is funded"
  let network ← vault.descriptorBackup
  let count := vault.nodes.length
  tryCatch (Ceremony.checkConfiguration vault.manifest configuration) fun reason =>
    throw s!"configuration.toml: {reason}. {again}"
  let policy := listed.any (·.1 == policyName)
  if policy then
    if let .error refusal := vault.vault.checkPolicy (← readArtifactText s!"{directory}/{policyName}" policyName) then
      throw s!"{policyName}: {refusal.code}: it is not the wallet policy of this vault. {again}"
  let _ ← scriptAt vault.vault.escapeDescriptor 0
  for destination in vault.vault.allowlist do
    let _ ← scriptAt destination 0
  return (vault, [s!"ok: {listed.size} files match {indexName}, generation {hash}",
    s!"ok: the public artifacts verify as one {vault.threshold}-of-{count} vault on network {network}",
    s!"ok: descriptor-backup.json names the vault_descriptor and network {network}",
    s!"ok: configuration.toml is public and matches the manifest, and the escape and Hot descriptors derive",
    if policy then s!"ok: {policyName} is this vault's wallet policy, for the devices that sign with it"
    else s!"no wallet policy file: this set has no {policyName}. If the ceremony took wallet_policy, this copy lost the file and " ++
      "its index entry: restore both from another copy"])

def verify (directory : String) (expected proof escape : Option String) (maxAge : Nat) : Run (String × Bool) := do
  let (vault, lines) ← publicSet directory expected
  let cold ← match proof with
    | some path => coldProof vault path maxAge
    | none => pure "NOT CHECKED: the cold keys (backup challenge, two recovery signatures, then --cold-proof FILE)"
  let keys ← match escape with
    | some path => escapeProof vault path maxAge
    | none =>
      pure (if "wsh(".toList.isPrefixOf vault.vault.escapeDescriptor.toList then
        "NOT CHECKED: the escape keys (backup challenge --escape-out, enough signatures, then --escape-proof FILE)"
      else "NOT CHECKED: the escape keys. The escape descriptor is not wsh, and no challenge exists for it")
  let complete := proof.isSome && escape.isSome
  let comparison := if proof.isSome || escape.isSome then ["Compare each proof transaction id with the one printed by backup challenge."] else []
  return ("\n".intercalate (lines ++ [cold, keys] ++ comparison ++ [
    if complete then "backup: verified" else "backup: INCOMPLETE, the public set verifies and the checks above were not run"]),
    complete)

end Operator.Backup
