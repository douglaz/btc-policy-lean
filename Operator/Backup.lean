import Operator.Recovery
import Operator.Ceremony

/-! The backup check: the saved public set is whole and of one generation, the cold keys in
    hand are the recovery branch's, and the escape wallet holds the sealed escape addresses.
    Every refusal names the file and the fix. -/

namespace Operator.Backup

open Verifier
open Node.BackendJson (field str bool)
open Psbt (Coin Packet)

/-- The challenge is a Recovery-shaped transaction over a coin that does not exist: its
    outpoint is 32 fresh random bytes and its lock time is the moment it was made. A cold
    signer signs it like any Recovery, and the signatures can move nothing. -/
def challengeTx (vault : Sealed) (nonce : ByteArray) (stamp : Nat) : Run S25.UnsignedTx := do
  let tx ← need (S25.recoveryTransaction vault.lock [⟨CoreTransaction.txidNumber nonce, 0⟩]
    [⟨vault.script.data.toList, 546⟩]) "the descriptor's lock is not a relative time lock"
  return { tx with locktime := stamp }

def challenge (vault : Sealed) (out : String) : Run String := do
  let some nonce ← Node.Secret.randomBytes 32 | throw "no randomness"
  let stamp ← Coordinator.unixNow
  let coin : Coin := { txid := nonce, vout := 0, amount := 1000, height := 0 }
  let packet ← need (Packet.build (← challengeTx vault nonce stamp) [coin] vault.witness (← vault.recoverySigners))
    "the challenge does not encode"
  writeText out (packet.text ++ "\n")
  return s!"challenge {packet.txid} made at {stamp}: two recovery keys sign {out}, then backup verify --cold-proof {out}"

private def coldProof (vault : Sealed) (path : String) (maxAge : Nat) : Run String := do
  let packet ← Packet.read path
  let tx := CoreTransaction.unpack packet.tx
  let input ← need packet.tx.inputs[0]? s!"{path}: not a cold-key challenge. Fix: make one with backup challenge"
  unless tx == (← challengeTx vault input.txid tx.locktime) do
    throw s!"{path}: not a cold-key challenge of this vault. Fix: make one with backup challenge for this sealed set"
  let now ← Coordinator.unixNow
  unless tx.locktime ≤ now + 300 && now ≤ tx.locktime + maxAge do
    throw s!"{path}: the challenge is older than {maxAge} s. Fix: make a fresh one with backup challenge and sign it again"
  let mut signers := []
  for (key, position) in vault.vault.template.recoveryKeys.zipIdx do
    if ← packet.signedBy 0 (← hexBytes key 33 "recovery key") then signers := signers ++ [position]
  unless signers.length ≥ 2 do
    throw (s!"{path}: {signers.length} of the recovery branch's three keys signed the challenge; two must. " ++
      "Fix: the cold keys in hand are not this vault's recovery keys, or one did not sign: find the right backups before relying on Recovery")
  return s!"ok: recovery keys at positions {signers} signed a challenge made {now - tx.locktime} s ago"

/-- The escape wallet must own the address of the sealed escape descriptor at every index a
    guardian admits. -/
private def escapeWallet (vault : Sealed) (core : Core) (wallet : String) (count : Nat) : Run String := do
  -- A watch-only wallet owns the addresses and cannot spend from them.
  let info ← core.call "getwalletinfo" "" wallet
  unless (← read (field info "private_keys_enabled" >>= bool) "private_keys_enabled") do
    throw (s!"escape wallet {wallet}: it is watch-only and holds no private key. " ++
      "Fix: point at the wallet that holds the escape descriptor's private keys")
  for index in [:count] do
    let script ← scriptAt vault.vault.escapeDescriptor index
    let decoded ← core.call "decodescript" s!"\"{hexEncode script}\""
    let address ← read (field decoded "address" >>= str) "address"
    let info ← core.call "getaddressinfo" (Json.quote address) wallet
    unless (← read (field info "ismine" >>= bool) "ismine") do
      throw (s!"escape wallet {wallet}: it does not hold the sealed escape address {address} (index {index}). " ++
        "Fix: import the escape descriptor's private keys into that wallet, or point at the wallet that holds them")
  return s!"ok: escape wallet {wallet} holds the sealed escape addresses at indexes 0 to {count - 1}"

private def sha (bytes : ByteArray) : String := hexEncode (sha256 bytes)

/-- The offline part: files against the index, the index against the manifest, the set
    against the verifier's reader. -/
private def publicSet (directory : String) (expected : Option String) : Run (Sealed × List String) := do
  let indexName := "backup-index.json"
  let indexBytes ← readRegular s!"{directory}/{indexName}" indexName
    s!"{indexName}: missing. Fix: copy the whole sealed folder again; the index is written by ceremony seal"
    s!"{indexName}: not a regular file. Fix: copy the whole sealed folder again"
  let index ← Json.parse (← need (String.fromUTF8? indexBytes) s!"{indexName} is not UTF-8 text") indexName
  let .object top := index | throw s!"{indexName}: it is not a JSON object. Fix: copy the sealed folder again"
  for (member, _) in top do
    unless member == "generation" || member == "files" do
      throw s!"{indexName}: it has the member {member}; MAN-33 allows only generation and files. Fix: copy the sealed folder again"
  let generation ← Json.str index "generation"
  let (some (.object listed)) := Json.field index "files" | throw s!"{indexName}: lists no files. Fix: copy the sealed folder again"
  let again := s!"Fix: restore it from another copy of generation {generation}"
  for name in Ceremony.artifactNames ++ ["descriptor-backup.json"] do
    unless listed.any (·.1 == name) do throw s!"{indexName}: does not list {name}. {again}"
  let policyName := Artifact.walletPolicy.filename
  let mut templates := []
  for (name, digest) in listed.toList do
    if name.contains '/' || begins name "." then throw s!"{indexName}: lists the unsafe name {name}. {again}"
    let member := (List.range Ceremony.maxGuardians).find? (s!"node-{·}.toml" == name)
    unless member.isSome || (Ceremony.artifactNames ++ ["descriptor-backup.json", policyName]).contains name do
      throw s!"{indexName}: lists {name}, which is no other file of the sealed set. {again}"
    let bytes ← readRegular s!"{directory}/{name}" name s!"{name}: missing from the backup. {again}"
      s!"{name}: not a regular file. {again}"
    unless Json.text digest == some (sha bytes) do
      throw s!"{name}: altered or truncated: its SHA-256 is not the one {indexName} records. {again}"
    if let some id := member then templates := (id, bytes) :: templates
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
  if let some (id, _) := templates.find? (·.1 ≥ count) then
    throw s!"{indexName}: lists node-{id}.toml, and the manifest has {count} members. {again}"
  for id in [:count] do
    let name := s!"node-{id}.toml"
    let some (_, bytes) := templates.find? (·.1 == id) | throw s!"{indexName}: does not list {name}. {again}"
    tryCatch (Ceremony.checkTemplate vault.manifest id bytes) fun reason =>
      throw (s!"{name}: {reason}. {again}. If it held a secret or a retired key-derivation or PIN slot field, " ++
        "remove it from the backup and replace the secret it exposed")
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
    s!"ok: {count} guardian templates hold no secret and match the manifest; the escape and Hot descriptors derive",
    if policy then s!"ok: {policyName} is this vault's wallet policy, for the devices that sign with it"
    else s!"no wallet policy file: this set has no {policyName}. If the ceremony took wallet_policy, this copy lost the file and " ++
      "its index entry: restore both from another copy"])

def verify (directory : String) (expected proof : Option String) (maxAge : Nat)
    (escape : Option (Core × String)) : Run (String × Bool) := do
  let (vault, lines) ← publicSet directory expected
  let cold ← match proof with
    | some path => coldProof vault path maxAge
    | none => pure "NOT CHECKED: the cold keys (backup challenge, two recovery signatures, then --cold-proof FILE)"
  let wallet ← match escape with
    | some (core, name) => escapeWallet vault core name (vault.vault.maxDerivationIndex + 1)
    | none => pure "NOT CHECKED: the escape wallet (--core, --core-auth and --escape-wallet NAME)"
  let complete := proof.isSome && escape.isSome
  return ("\n".intercalate (lines ++ [cold, wallet,
    if complete then "backup: verified" else "backup: INCOMPLETE, the public set verifies and the checks above were not run"]),
    complete)

end Operator.Backup
