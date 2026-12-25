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
    alone, which keeps the reader that predates revision 5's later limits (`OPR-12`). -/
def Sealed.load (directory : String) (cold := false) : Run Sealed := do
  let vault ← match ← readArtifacts directory cold with
    | .ok vault => pure vault
    | .error refusal => throw s!"the sealed set in {directory} is refused: {refusal.code}"
  let text ← readArtifactText s!"{directory}/manifest.json" "manifest.json"
  let manifest ← need (decodeManifest text .endorsed cold).toOption "manifest.json changed while it was read"
  let witness ← need (decodeTemplate vault.template) "the vault template has no witness script"
  return { directory, vault, manifest, witness, script := p2wsh witness }

/-- `OPS-23` and `WIR-43`: `descriptor-backup.json` is one JSON object of exactly two members,
    `vault_descriptor` and `network`, and both are this vault's. Any other member is refused, the
    earlier spelling `descriptor` included. Returns the network it names. `cold` reads it without
    `MAN-33`'s size limit, as `OPR-74` keeps Recovery's reader. -/
def Sealed.descriptorBackup (vault : Sealed) (cold := false) : Run String := do
  let name := "descriptor-backup.json"
  let again := "Fix: restore it from a copy of this generation, or write the sealed set again with ceremony seal"
  let path := s!"{vault.directory}/{name}"
  let backup ← Json.parse (← if cold then readText path else readArtifactText path name) name
  let .object members := backup | throw s!"{name}: it is not a JSON object. {again}"
  for (member, _) in members do
    if member == "descriptor" then
      throw (s!"{name}: it names the descriptor under the retired member descriptor, and OPS-23 requires " ++
        s!"vault_descriptor. Fix: write the file again with the members vault_descriptor (the text of " ++
        s!"descriptor.txt) and network ({vault.vault.network}), then record its new SHA-256 in backup-index.json")
    unless member == "vault_descriptor" || member == "network" do
      throw s!"{name}: it has the member {member}; OPS-23 allows only vault_descriptor and network. {again}"
  let some descriptor := (Json.field backup "vault_descriptor").bind Json.text
    | throw s!"{name}: it names no vault_descriptor, so it cannot locate the coins. {again}"
  let network := ((Json.field backup "network").bind Json.text).getD ""
  if network == "" then
    throw s!"{name}: it names no network. {again}; a descriptor without its network is not a usable backup"
  unless network == vault.vault.network do
    throw s!"{name}: it names network {network}, the manifest {vault.vault.network}. {again}"
  unless descriptor == vault.manifest.vaultDescriptor do
    throw s!"{name}: its vault_descriptor is not the manifest's. {again}"
  return network

def Sealed.threshold (s : Sealed) : Nat := s.vault.template.threshold

def Sealed.lock (s : Sealed) : Nat := s.vault.template.recoveryTimelock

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

structure Core where
  client : Node.Rpc.Client

/-- `--core HOST:PORT` on this machine and `--core-auth FILE` holding `user:password`, as
    Bitcoin Core writes its cookie. -/
def Core.open (args : Args) : Run Core := do
  let auth ← readLine (← args.one "core-auth")
  unless (auth.splitOn ":").length ≥ 2 do throw "--core-auth must hold user:password"
  return ⟨Node.Rpc.localCore (← args.one "core") (Psbt.base64 auth.toUTF8)⟩

def lift (action : Node.Http.Call α) (what : String) : Run α := do
  match ← action.run with
  | .ok value => return value
  | .error failure => throw s!"{what} failed: {repr failure}"

/-- `OPR-50`: 60 seconds for an ordinary read, 600 for the full UTXO scan alone. -/
def Core.call (core : Core) (method : String) (params := "") (wallet := "") : Run J :=
  lift (Node.Rpc.call core.client method params wallet (build := method == "scantxoutset")) s!"Bitcoin Core {method}"

def read (value : Node.BackendJson.Read α) (what : String) : Run α :=
  need value.toOption s!"unexpected Bitcoin Core reply: {what}"

open Node.BackendJson in
/-- Every confirmed coin on the vault script, from the UTXO set of the operator's own Core. -/
def Core.coins (core : Core) (s : Sealed) : Run (List Coin) := do
  let reply ← core.call "scantxoutset" s!"\"start\",[\"raw({hexEncode s.script})\"]"
  let rows ← read (field reply "unspents" >>= array) "scantxoutset unspents"
  rows.mapM fun row => do
    let txid ← read (field row "txid" >>= hex) "txid"
    unless txid.size == 32 do throw "unexpected txid"
    return { txid := Psbt.reversed txid, vout := ← read (field row "vout" >>= nat) "vout"
             amount := ← read (field row "amount" >>= amount) "amount"
             height := ← read (field row "height" >>= nat) "height" }

open Node.BackendJson in
/-- The median time past of a block at one height of the active chain. -/
def Core.medianTime (core : Core) (height : Nat) : Run Nat := do
  let hash ← read (str (← core.call "getblockhash" (toString height))) "block hash"
  let header ← core.call "getblockheader" s!"\"{hash}\""
  read (field header "mediantime" >>= nat) "mediantime"

open Node.BackendJson in
def Core.tip (core : Core) : Run (Nat × Nat) := do
  let info ← core.call "getblockchaininfo"
  return (← read (field info "blocks" >>= nat) "blocks", ← read (field info "mediantime" >>= nat) "mediantime")

/-- `TXID:VOUT` as Bitcoin Core prints it. -/
def parseOutpoint (text : String) : Run (ByteArray × Nat) := do
  let [txid, vout] := text.splitOn ":" | throw s!"{text} is not TXID:VOUT"
  return (Psbt.reversed (← hexBytes txid 32 "txid"), ← need vout.toNat? s!"{text} is not TXID:VOUT")

/-- Chosen coins from `--coin TXID:VOUT`, or every vault coin when none is named. -/
def Core.chosen (core : Core) (s : Sealed) (args : Args) : Run (List Coin) := do
  let coins ← core.coins s
  let named ← (args.all "coin").mapM parseOutpoint
  let mut chosen := if named.isEmpty then coins else []
  for (txid, vout) in named do
    let coin ← need (coins.find? fun coin => coin.txid == txid && coin.vout == vout)
      s!"{hexEncode (Psbt.reversed txid)}:{vout} is not an unspent confirmed vault coin"
    chosen := chosen ++ [coin]
  if chosen.isEmpty then throw "the vault holds no confirmed coin"
  return chosen

/-- Writes the secret as one line of lowercase hex to a new owner-only file. It never replaces
    one. The text is made and written as bytes that are wiped, never as a string. -/
def writeSecret (path : String) (secret : ByteArray) : Run Unit := do
  let line := Node.Secret.frameHex .empty secret "\n".toUTF8
  let written ← attempt (Node.Secret.withBytes line (Node.Secret.writePrivate path ·)) s!"cannot write {path}"
  unless written do throw s!"{path} exists already or cannot be written"

/-- A file of `size` secret bytes as one line of lowercase hex, read and decoded as bytes that
    are wiped, never as a string. -/
def readSecret (path : String) (size : Nat) (what : String) : Run ByteArray := do
  let some text ← Node.Secret.readSecretFile path | throw s!"cannot read {path}"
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
def newKey (path : String) : Run String := do
  let some scalar ← Node.Secret.randomBytes 32 | throw "no randomness"
  -- Loading consumes the scalar, so the file is written first and removed if the key is unusable.
  try writeSecret path scalar
  catch reason =>
    Node.Secret.wipe scalar
    throw reason
  let made : Run String := do
    let .ok key ← Node.Secret.loadKey scalar | throw "the drawn scalar is out of range: run it again"
    let some point ← Node.Secret.publicKey key | throw "the key has no public key"
    return s!"pubkey {hexEncode point}\n{path} written, owner-only: it is a secret"
  tryCatch made fun reason => do
    let _ ← (IO.FS.removeFile path).toBaseIO
    throw reason

end Operator
