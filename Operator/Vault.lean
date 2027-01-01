import Operator.Psbt
import Node.Rpc
import Verifier.DestinationScan
import Verifier.Validate

/-! The sealed set as the kit reads it, and the operator's own Bitcoin Core. -/

namespace Operator

open Verifier
open Node.BackendJson (J)
open Psbt (Coin)

structure Sealed where
  directory : String
  vault : LiveVault
  manifest : ArtifactSchema.Manifest
  witness : ByteArray
  script : ByteArray

/-- Every command starts from a set the offline verifier's reader accepts. `cold` is for Recovery
    alone, which keeps the reader that predates revision 5's later limits and the refusal of a
    repeated channel key (`OPR-12`). -/
def Sealed.load (directory : String) (cold := false) : Run Sealed := do
  let vault ← match ← readArtifacts directory cold with
    | .ok vault => pure vault
    | .error refusal => throw s!"the sealed set in {directory} is refused: {refusal.code}"
  let text ← readArtifactText s!"{directory}/manifest.json" "manifest.json"
  let manifest ← need (decodeManifest text .endorsed cold).toOption "manifest.json changed while it was read"
  let witness ← need (decodeTemplate vault.template) "the vault template has no witness script"
  return { directory, vault, manifest, witness, script := p2wsh witness }

private def restoreBackup : String :=
  "Fix: restore it from a verified copy of this generation"

/-- `OPS-23` and `WIR-43`: `descriptor-backup.json` is one JSON object of exactly two members,
    `vault_descriptor` and `network`. Any other member is refused, the earlier spelling `descriptor`
    included. `cold` reads it without `MAN-33`'s size limit, as `OPR-74` keeps Recovery's reader. -/
def readDescriptorBackup (path : String) (cold := false) : Run (String × String) := do
  let (name, again) := ("descriptor-backup.json", restoreBackup)
  let backup ← Json.parse (← if cold then readText path else readArtifactText path name) name
  let .object members := backup | throw s!"{name}: it is not a JSON object. {again}"
  for (member, _) in members do
    if member == "descriptor" then
      throw (s!"{name}: it names the descriptor under the retired member descriptor, and OPS-23 requires " ++
        "vault_descriptor. Fix: write the file again with the members vault_descriptor (the text of " ++
        "descriptor.txt) and network, then record its new SHA-256 in backup-index.json")
    unless member == "vault_descriptor" || member == "network" do
      throw s!"{name}: it has the member {member}; OPS-23 allows only vault_descriptor and network. {again}"
  let some descriptor := (Json.field backup "vault_descriptor").bind Json.text
    | throw s!"{name}: it names no vault_descriptor, so it cannot locate the coins. {again}"
  let network := ((Json.field backup "network").bind Json.text).getD ""
  if network == "" then
    throw s!"{name}: it names no network. {again}; a descriptor without its network is not a usable backup"
  return (descriptor, network)

/-- The set's own `descriptor-backup.json`, both of whose members are this vault's. Returns its network. -/
def Sealed.descriptorBackup (vault : Sealed) (cold := false) : Run String := do
  let (name, again) := ("descriptor-backup.json", restoreBackup)
  let (descriptor, network) ← readDescriptorBackup s!"{vault.directory}/{name}" cold
  unless network == vault.vault.network do
    throw s!"{name}: it names network {network}, the manifest {vault.vault.network}. {again}"
  unless descriptor == vault.manifest.vaultDescriptor do
    throw s!"{name}: its vault_descriptor is not the manifest's. {again}"
  return network

/-- `OPR-94`: the definite keys of a checked wallet policy file with their derivation values. The file has the
    user key first and the three recovery keys last. -/
private def signers (accounts : List WalletPolicy.Account) : Psbt.Signers :=
  accounts.map fun account => (account.child, account.derivation)

private def policyFault (path : String) (refusal : Refusal) : String :=
  s!"{path}: {refusal.code}: it is not the wallet policy of this vault. {restoreBackup}"

/-- `OPR-94`: what the set's own `wallet-policy.json` names, once it passed `MAN-48`'s check: nothing for a
    vault without the file. `CNF-187`: a file that the index names and the folder lacks is refused, and so
    are a file that the index does not name and an index that is there and cannot be read, except in Recovery
    (`cold`), which goes on with what the folder has. -/
private def Sealed.policy (vault : Sealed) (cold := false) : Run Psbt.Signers := do
  let name := Artifact.walletPolicy.filename
  let path := s!"{vault.directory}/{name}"
  let (index, indexName) := (s!"{vault.directory}/backup-index.json", Artifact.backupIndex.filename)
  let read : Run Bool := do
    unless ← Artifact.backupIndex.present vault.directory do return false
    let bytes ← readRegular index indexName s!"cannot read {index}" s!"{indexName}: not a regular file. {restoreBackup}"
    let text ← need (String.fromUTF8? bytes) s!"{indexName} is not UTF-8 text"
    match indexNamesPolicy text with
    | .ok named => return named
    | .error reason => throw s!"{(Refusal.backupIndex reason).code}: {indexName} cannot be read. {restoreBackup}"
  let named ← if cold then tryCatch read fun _ => pure false else read
  unless ← Artifact.walletPolicy.present vault.directory do
    if named then throw s!"{name}: missing from the sealed set. {restoreBackup}"
    return []
  unless named || cold do throw s!"{name}: {indexName} does not name it. {restoreBackup}"
  let bytes ← readRegular path name s!"cannot read {path}" s!"{name}: not a regular file. {restoreBackup}"
  let text ← need (String.fromUTF8? bytes) s!"{name} is not UTF-8 text"
  let accounts ← liftExcept ((vault.vault.checkPolicy text).mapError (policyFault name))
  return signers accounts

def Sealed.userSigners (vault : Sealed) : Run Psbt.Signers := return (← vault.policy).take 1

def recoverySigners (signers : Psbt.Signers) : Psbt.Signers := signers.drop (signers.length - 3)

def Sealed.recoverySigners (vault : Sealed) (cold := false) : Run Psbt.Signers := return Operator.recoverySigners (← vault.policy cold)

/-- The same from a copy of the file beside the descriptor backup, against that descriptor. -/
def readPolicy (path network : String) (template : VaultTemplate) : Run Psbt.Signers := do
  let text ← readArtifactText path Artifact.walletPolicy.filename
  return Operator.recoverySigners (signers (← liftExcept ((template.accounts network text).mapError (policyFault path))))

def Sealed.threshold (s : Sealed) : Nat := s.vault.template.threshold

def Sealed.lock (s : Sealed) : Nat := s.vault.template.recoveryTimelock

/-- The seconds that the Recovery lock of a coin lasts (`OPR-62`). -/
def lockSecs (lock : Nat) : Nat := (lock - 0x00400000) * 512

def Sealed.nodes (s : Sealed) : List ArtifactSchema.Node := s.manifest.nodes.toList

def Sealed.routable (s : Sealed) : Bool :=
  s.nodes.all fun node => node.endpoints.all (SocketAddress.form · == some .routable)

/-- V9: the built-in signer is for test networks. It has no setting that lets it sign for
    mainnet. -/
def Sealed.testNetwork (s : Sealed) : Run Unit := do
  if s.vault.network == "bitcoin" then
    throw "the built-in test signer never signs for network bitcoin: use an external signer"

/-- The script a wildcard descriptor gives at one index. -/
def scriptAt (descriptor : String) (index : Nat) : Run ByteArray := do
  let parsed ← need (DestinationScan.Descriptor.parse descriptor).toOption "descriptor does not parse"
  let path ← need parsed.paths[0]? "descriptor has no path"
  match path.derive index with
  | .ok (some script) => return script
  | _ => throw s!"descriptor has no script at index {index}"

/-- What is wrong with a secret file, by the reason its reader gave (`OPR-16`). The path is named, and
    nothing of the file. -/
def secretFault (path : String) (limit : Nat) : Nat → String
  | 1 => s!"cannot read {path}: there is no such file"
  | 2 => s!"cannot read {path}: it is a symbolic link. Name the file itself"
  | 3 => s!"cannot read {path}: it is not a regular file"
  | 4 => s!"cannot read {path}: it is not owner-only. Make it yours alone, with mode 0600"
  | 5 => s!"cannot read {path}: it holds more than {limit} bytes"
  | 6 => s!"{path} must hold one line of UTF-8 text, user:password"
  | _ => s!"cannot read {path}"

/-- The bytes of a secret file, which the caller wipes. -/
def openSecret (path : String) (limit : Nat) (trim := true) : Run ByteArray := do
  match ← Node.Secret.readSecretFile path limit.toUInt32 trim with
  | .ok text => return text
  | .error reason => throw (secretFault path limit reason)

/-- The most bytes the cookie file may hold (`OPR-17`). -/
def cookieLimit : Nat := 4096

/-- `OPR-84`: what the composition of a Spend may take in one bracket, and in memory over the whole
    command. Only a test gives other values. -/
structure Budget where
  rows : Nat := 1024
  calls : Nat := 7173
  raw : Nat := 1073741824
  decoded : Nat := 268435456
  parents : Nat := 134217728
  live : Nat := 536870912

/-- What one bracket has taken. -/
structure Spent where
  calls : Nat := 0
  raw : Nat := 0
  decoded : Nat := 0
  parents : Nat := 0

structure Meter where
  budget : Budget
  spent : IO.Ref Spent
  /-- The size of the last complete reply. -/
  last : IO.Ref Nat

/-- The refusal when a limit of `OPR-84` is used up. -/
def exhausted (what : String) (limit : Nat) : String := s!"composition budget exhausted: {limit} {what}"

/-- Charges one call, and gives the most its reply may hold with the refusal of a larger one. -/
def Meter.open (meter : Meter) (hex : Bool) (most : Nat) : Run (Nat × Option String) := do
  let (spent, budget) := (← meter.spent.get, meter.budget)
  unless spent.calls < budget.calls do throw (exhausted "backend calls" budget.calls)
  meter.spent.modify fun spent => { spent with calls := spent.calls + 1 }
  let raw := budget.raw - spent.raw
  let decoded := (budget.decoded - spent.decoded) * (if hex then 2 else 1)
  return if most ≤ raw && most ≤ decoded then (most, none)
    else if raw ≤ decoded then (raw, some (exhausted "bytes of raw replies" budget.raw))
    else (decoded, some (exhausted "bytes of decoded data" budget.decoded))

/-- Charges the reply that came. -/
def Meter.close (meter : Meter) (hex : Bool) : Run Unit := do
  let size ← meter.last.get
  meter.spent.modify fun spent =>
    { spent with raw := spent.raw + size, decoded := spent.decoded + (if hex then size / 2 else size) }

/-- The operator's own Bitcoin Core and the path of its credential. -/
structure Core where
  client : Node.Rpc.Client
  auth : String := ""
  meter : Option Meter := none

/-- The same Bitcoin Core with every read of a bracket charged to a new meter. -/
def Core.metered (core : Core) (budget : Budget) : BaseIO (Core × Meter) := do
  let meter : Meter := ⟨budget, ← IO.mkRef {}, ← IO.mkRef 0⟩
  let post := fun path payload limit millis fence => do
    let reply ← core.client.post path payload limit millis fence
    meter.last.set reply.size
    return reply
  return ({ core with client := { core.client with post }, meter := some meter }, meter)

/-- `--core HOST:PORT` on this machine and the path `--core-auth`, which is not read here. -/
def Core.named (args : Args) : Run (String × String) := do
  let path ← args.one "core-auth"
  let endpoint ← args.one "core"
  unless (Node.Http.loopback endpoint).toOption.isSome do misuse "--core must be 127.0.0.1:PORT"
  return (endpoint, path)

/-- `OPR-17`: the credential of one exchange in base64, which the exchange wipes. `--core-auth FILE` holds
    `user:password`, as Bitcoin Core writes its cookie. Its other copy is wiped here. -/
private def credential (path : String) : Node.Http.Call ByteArray := do
  match ← Node.Secret.readSecretFile path cookieLimit.toUInt32 with
  | .error reason => throw (.credential reason)
  | .ok text =>
    let encoded ← liftM <| Node.Secret.withBytes text fun text => pure
      (if text.validateUTF8 && Node.Secret.anyByte text (· == 58) && !Node.Secret.anyByte text (· < 32) then
        some (Node.Secret.base64 text) else none)
    let some encoded := encoded | throw (.credential 6)
    return encoded

/-- Bitcoin Core writes a new cookie at each start, so the file is read again for each exchange. One
    that is gone then means that Core stopped, like a refused connection. -/
def Core.open (args : Args) : Run Core := do
  let (endpoint, path) ← Core.named args
  match ← (credential path).run with
  | .ok first => Node.Secret.wipe first
  | .error (.credential reason) => throw (secretFault path cookieLimit reason)
  | .error _ => throw s!"cannot read {path}"
  let again := tryCatch (credential path) fun failure =>
    throw (if failure == .credential 1 then .transport else failure)
  return { client := Node.Rpc.cookieCore endpoint again, auth := path }

/-- A failed call in closed words. A number that Bitcoin Core chose is named only when it is one of its
    own error codes (`OPR-8`). -/
def Core.explain (core : Core) : Node.Http.Failure → String
  | .timeout => "no complete reply before the deadline"
  | .transport => "no connection, or it was lost"
  | .unavailable => "Bitcoin Core can serve no call at the moment"
  | .oversized => "the reply is over the limit"
  | .rpc code =>
    if [-1, -3, -4, -5, -8, -18, -19, -20, -22, -25, -26, -27, -28, -32600, -32601, -32602, -32603, -32700].contains code then
      s!"error {code}" else "an unknown error"
  | .credential reason => secretFault core.auth cookieLimit reason
  | .framing | .redirect => "no usable HTTP reply. Is the credential right?"
  | _ => "a reply outside its shape"

def Core.lift (core : Core) (action : Node.Http.Call α) (what : String) : Run α := do
  match ← action.run with
  | .ok value => return value
  | .error failure => throw s!"{what} failed: {core.explain failure}"

/-- `OPR-50`'s cap on one reply. -/
def replyLimit : Nat := 16 * 1024 * 1024

/-- One ordinary read, under `WTC-4`'s quick deadline. The vault's coins come from
    `Core.inventory` alone. -/
def Core.call (core : Core) (method : String) (params := "") (wallet := "") : Run J :=
  core.lift (Node.Rpc.call core.client method params wallet replyLimit) s!"Bitcoin Core {method}"

def read (value : Node.BackendJson.Read α) (what : String) : Run α :=
  need value.toOption s!"unexpected Bitcoin Core reply: {what}"

/-- `TXID:VOUT` as Bitcoin Core prints it. -/
def parseOutpoint (text : String) : Run (ByteArray × Nat) := do
  let fault {α} : Run α := misuse s!"{text} is not TXID:VOUT"
  let [txid, vout] := text.splitOn ":" | fault
  let some txid := (hexDecode txid).filter fun bytes => bytes.size == 32 && hexEncode bytes == txid | fault
  return (Psbt.reversed txid, ← vout.toNat?.getDM fault)

/-- Writes the secret as one line of lowercase hex to a new owner-only file. It never replaces
    one. The text is made and written as bytes that are wiped, never as a string. -/
def writeSecret (path : String) (secret : ByteArray) : Run Unit := do
  let line := Node.Secret.frameHex .empty secret "\n".toUTF8
  let written ← attempt (Node.Secret.withBytes line (Node.Secret.writePrivate path ·)) s!"cannot write {path}"
  unless written do throw s!"{path} exists already or cannot be written"

/-- A file of `size` secret bytes as one line of lowercase hex, read and decoded as bytes that
    are wiped, never as a string. -/
def readSecret (path : String) (size : Nat) (what : String) : Run ByteArray := do
  let text ← openSecret path 256
  let decoded ← attempt (Node.Secret.withBytes text fun text => pure (Node.Secret.decodeHex text size))
    s!"cannot read {path}"
  need decoded s!"{what} must be {size} bytes of lowercase hex"

/-- A 32-byte scalar file as a signing key held under the shim's lock. -/
def loadKey (path what : String) : Run Node.Secret.Key := do
  let scalar ← readSecret path 32 what
  let loaded ← Node.Secret.loadKey scalar
  Node.Secret.wipe scalar
  match loaded with
  | .ok key => return key
  | .error _ => throw s!"{what} is not a valid secp256k1 scalar"

/-- A fresh key file and its public key: the coordinator's request key, or a throwaway key
    for the test signer. A user or recovery key of a real vault comes from the signer that
    holds it, never from here. -/
def newKey (path : String) (draw : BaseIO (Option ByteArray) := Node.Secret.randomBytes 32) : Run String := do
  unless ← Node.Secret.lockProcess true do throw "could not lock the key generation memory"
  for _ in [:64] do
    let some scalar ← draw | throw "no randomness"
    try
      match ← Node.Secret.loadKey (scalar.extract 0 scalar.size) with
      | .error 1 => continue
      | .error _ => throw "could not load the drawn key"
      | .ok key =>
        let some point ← Node.Secret.publicKey key | throw "the key has no public key"
        writeSecret path scalar
        IO.eprintln "Losing this secret without a backup disables Normal spending. Back it up separately from the sealed set."
        return s!"pubkey {hexEncode point}\n{path} written, owner-only: it is a secret"
    finally Node.Secret.wipe scalar
  throw "no valid scalar was drawn"

end Operator
