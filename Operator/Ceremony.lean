import Operator.Common
import Node.Toml
import Verifier.DescriptorGrammar
import Verifier.Reader
import Verifier.SHA256

/-! The coordinator's side of the ceremony. It combines what the guardians publish and holds
    no secret: every input is a public key, an endpoint or a policy number. -/

namespace Operator.Ceremony

open Verifier
open Verifier.StrictJson (Value)

/-- What a guardian's template shows where the guardian writes the credential `key`. -/
private def placeholder (key : String) : String := (Node.Toml.placeholders.lookup key).getD ""

structure Guardian where
  signing : String
  channel : String
  endpoints : List String
  backend : String
  listenAddr : Option String

structure EscapeOperator where
  endpoint : String
  recipient : Nat
  tlsKey : Option String

/-- `MAN-23`'s `[pin_attempt_budget]`, with its defaults for any key the ceremony input omits. -/
structure PinBudget where
  maxAttempts : Nat := 5
  window : Nat := 3600
  backoff : List Nat := [0]
  lockout : Nat := 900

structure Spec where
  network : String
  user : String
  recovery : List String
  lock : Nat
  coordinator : String
  escape : String
  allowlist : List String
  policy : Value
  guardians : List Guardian
  escapeOperator : Option EscapeOperator
  readAuth : Bool
  pinBudget : PinBudget

def manifestNumbers : List String :=
  ["max_msg_bytes", "hot_max_per_tx", "hot_max_per_window", "hot_window_secs", "max_derivation_index",
   "escape_feerate_floor", "escape_coverage_pct", "policy_version", "refresh_min_interval_secs",
   "refresh_max_feerate"]

/-- Node-local timing a template states: the first two always, the rest when the spec does. -/
def localNumbers : List String :=
  ["hold_secs", "max_commitment_age_secs", "combine_slack_secs", "duress_delay_secs", "epsilon_secs",
   "delivery_horizon_secs"]

/-- A coordinator file holds public values only, so a member it does not know is refused. -/
private def members (value : Value) (known : List String) (what : String) : Run Unit := do
  let .object members := value | throw s!"{what} must be an object"
  for (name, _) in members do
    unless known.contains name do throw s!"{what} has the unknown member {name}"

private def canonical (descriptor : String) : Run String :=
  match Verifier.DescriptorGrammar.parse descriptor with
  | .ok parsed => pure parsed.canonical
  | .error _ => throw s!"descriptor does not parse: {descriptor}"

private def routable (endpoints : List String) : Bool :=
  endpoints.all (Verifier.SocketAddress.form · == some .routable)

/-- `MAN-9` and `MAN-45`: a guardian takes `listen_addr` under the routable form only, as an address
    its listener can bind with the port of its first endpoint. -/
private def checkListenAddr (endpoints : List String) (addr : String) : Run Unit := do
  unless routable endpoints do throw "listen_addr needs routable endpoints: it is refused on loopback"
  let port := (endpoints.head?.bind Verifier.SocketAddress.parse).map (·.port)
  unless (port.bind (Verifier.SocketAddress.bindable addr)).isSome do
    throw s!"listen_addr {addr} must be 0.0.0.0, [::] or a routable IP literal, with the first endpoint's port"

private def guardian (value : Value) : Run Guardian := do
  members value ["signing_pubkey", "channel_pubkey", "endpoints", "chain_backend", "listen_addr"] "guardian"
  let endpoints ← Json.strings value "endpoints"
  let listenAddr ← Json.optStr value "listen_addr"
  if let some addr := listenAddr then checkListenAddr endpoints addr
  return {
    signing := ← Json.str value "signing_pubkey"
    channel := ← Json.str value "channel_pubkey"
    endpoints
    backend := ← Json.str value "chain_backend"
    listenAddr }

/-- `WIR-14`'s optional `pin_attempt_budget`: `MAN-23`'s four keys, each optional, in its ranges. -/
private def readPinBudget (value : Option Value) : Run PinBudget := do
  let some entry := value | return {}
  members entry ["max_attempts", "window_secs", "backoff_schedule", "lockout_secs"] "pin_attempt_budget"
  let defaults : PinBudget := {}
  let bounded := fun (item : Value) (name : String) => do
    let n ← need (Json.nat item) s!"pin_attempt_budget {name} must be a whole number"
    unless n < 2 ^ 64 do throw s!"pin_attempt_budget {name} is out of range"
    return n
  let number := fun (name : String) (fallback : Nat) =>
    match Json.field entry name with
    | none => pure fallback
    | some item => bounded item name
  let maxAttempts ← number "max_attempts" defaults.maxAttempts
  let window ← number "window_secs" defaults.window
  let lockout ← number "lockout_secs" defaults.lockout
  let backoff ← match Json.field entry "backoff_schedule" with
    | none => pure defaults.backoff
    | some list => do
      let items ← need (Json.items list) "pin_attempt_budget backoff_schedule must be an array"
      items.toList.mapM (bounded · "backoff_schedule")
  unless 1 ≤ maxAttempts && maxAttempts ≤ 1024 do throw "pin_attempt_budget max_attempts must be 1 to 1024"
  unless 1 ≤ window do throw "pin_attempt_budget window_secs must be at least 1"
  unless !backoff.isEmpty do throw "pin_attempt_budget backoff_schedule must not be empty"
  unless 1 ≤ lockout do throw "pin_attempt_budget lockout_secs must be at least 1"
  return { maxAttempts, window, backoff, lockout }

def Spec.read (text : String) : Run Spec := do
  let value ← Json.parse text "ceremony spec"
  members value ["network", "user_pubkey", "recovery_pubkeys", "recovery_timelock", "coordinator_auth_pubkey",
    "escape_descriptor", "hot_allowlist", "policy", "guardians", "escape_operator", "read_auth",
    "pin_attempt_budget"] "ceremony spec"
  let policy ← need (Json.field value "policy") "missing member policy"
  members policy (manifestNumbers ++ localNumbers) "policy"
  let escapeOperator ← (Json.field value "escape_operator").mapM fun entry => do
    members entry ["endpoint", "recipient", "tls_pubkey_hex"] "escape_operator"
    let recipient ← Json.num entry "recipient"
    -- `MAN-42`: the recipient is a 32-bit number.
    unless recipient < 2 ^ 32 do throw "escape_operator recipient must be 0 to 4294967295"
    return { endpoint := ← Json.str entry "endpoint", recipient
             tlsKey := ← Json.optStr entry "tls_pubkey_hex" : EscapeOperator }
  let guardians ← (← Json.list value "guardians").mapM guardian
  -- `WIR-14`: `read_auth` is a boolean; omission is false.
  let readAuth ← match Json.field value "read_auth" with
    | none => pure false
    | some (.bool flag) => pure flag
    | some _ => throw "read_auth must be true or false"
  return {
    network := ← Json.str value "network"
    user := ← Json.str value "user_pubkey"
    recovery := ← Json.strings value "recovery_pubkeys"
    lock := ← Json.num value "recovery_timelock"
    coordinator := ← Json.str value "coordinator_auth_pubkey"
    escape := ← canonical (← Json.str value "escape_descriptor")
    allowlist := ← (← Json.strings value "hot_allowlist").mapM canonical
    policy
    -- MAN-4: node ids follow the signing keys.
    guardians := guardians.mergeSort (·.signing ≤ ·.signing)
    escapeOperator
    readAuth
    pinBudget := ← readPinBudget (Json.field value "pin_attempt_budget") }

def Spec.descriptor (spec : Spec) : Run String := do
  let threshold := (spec.guardians.length + 1) / 2
  let nodes := ",".intercalate (spec.guardians.map (·.signing))
  let body := s!"wsh(or_i(and_v(v:pk({spec.user}),multi({threshold},{nodes}))," ++
    s!"and_v(v:older({spec.lock}),multi(2,{",".intercalate spec.recovery}))))"
  let some checksum := Verifier.descriptorChecksum body | throw "vault descriptor has no checksum"
  return body ++ "#" ++ checksum

/-- The manifest the spec states, sealed with the hash the shared validator computes. -/
def Spec.manifest (spec : Spec) (endorsements : List String) : Run ArtifactSchema.Manifest := do
  let descriptor ← spec.descriptor
  let number := fun name => Int.ofNat <$> Json.num spec.policy name
  let nodes := (spec.guardians.zipIdx.zip endorsements).map fun ((guardian, id), endorsement) =>
    (⟨Int.ofNat id, guardian.signing, guardian.channel, guardian.endpoints.toArray, endorsement⟩ : ArtifactSchema.Node)
  let draft : ArtifactSchema.Manifest := {
    walletId := hexEncode (sha256 descriptor.toUTF8)
    vaultDescriptor := descriptor
    manifestHash := ""
    coordinatorAuthPubkey := spec.coordinator
    network := spec.network
    escapeDescriptor := spec.escape
    hotAllowlist := ((spec.allowlist.filter (· != spec.escape)).eraseDups.mergeSort (· ≤ ·)).toArray
    protocolVersion := Int.ofNat Verifier.Encoding.wireRevision
    t := Int.ofNat ((spec.guardians.length + 1) / 2)
    n := Int.ofNat spec.guardians.length
    recoveryTimelock := Int.ofNat spec.lock
    maxMsgBytes := ← number "max_msg_bytes"
    hotMaxPerTx := ← number "hot_max_per_tx"
    hotMaxPerWindow := ← number "hot_max_per_window"
    hotWindowSecs := ← number "hot_window_secs"
    maxDerivationIndex := ← number "max_derivation_index"
    escapeFeerateFloor := ← number "escape_feerate_floor"
    escapeCoveragePct := ← number "escape_coverage_pct"
    policyVersion := ← number "policy_version"
    refreshMinIntervalSecs := ← number "refresh_min_interval_secs"
    refreshMaxFeerate := ← number "refresh_max_feerate"
    nodes := nodes.toArray }
  match Verifier.validateAssembly draft descriptor draft.walletId spec.coordinator with
  | .ok checked => return { draft with manifestHash := hexEncode checked.manifestHash }
  | .error refusal => throw s!"the shared validator refuses the assembly: {refusal.code}"

def manifestJson (m : ArtifactSchema.Manifest) (endorsed : Bool) : String :=
  let text := Json.quote
  let strings := fun (values : Array String) => Json.array (values.toList.map text)
  let node := fun (node : ArtifactSchema.Node) => Json.object ([
    ("node_id", toString node.nodeId), ("signing_pubkey", text node.signingPubkey),
    ("channel_pubkey", text node.channelPubkey), ("transport_endpoints", strings node.endpoints)] ++
    (if endorsed then [("channel_endorsement", text node.channelEndorsement)] else [])) "    "
  Json.object [
    ("protocol_version", toString m.protocolVersion), ("network", text m.network),
    ("wallet_id", text m.walletId), ("vault_descriptor", text m.vaultDescriptor),
    ("manifest_hash", text m.manifestHash), ("coordinator_auth_pubkey", text m.coordinatorAuthPubkey),
    ("escape_descriptor", text m.escapeDescriptor), ("hot_allowlist", strings m.hotAllowlist),
    ("t", toString m.t), ("n", toString m.n), ("recovery_timelock", toString m.recoveryTimelock),
    ("max_msg_bytes", toString m.maxMsgBytes), ("hot_max_per_tx", toString m.hotMaxPerTx),
    ("hot_max_per_window", toString m.hotMaxPerWindow), ("hot_window_secs", toString m.hotWindowSecs),
    ("max_derivation_index", toString m.maxDerivationIndex),
    ("escape_feerate_floor", toString m.escapeFeerateFloor),
    ("escape_coverage_pct", toString m.escapeCoveragePct), ("policy_version", toString m.policyVersion),
    ("refresh_min_interval_secs", toString m.refreshMinIntervalSecs),
    ("refresh_max_feerate", toString m.refreshMaxFeerate),
    ("nodes", "[\n    " ++ ",\n    ".intercalate (m.nodes.toList.map node) ++ "\n  ]")] ++ "\n"

private def line (name value : String) : String := s!"{name} = {value}\n"

/-- One member's configuration without its secrets: each `REPLACE-ON-THE-GUARDIAN` value is
    written on the guardian. The guardian's keys and PIN slots stay in its process memory. -/
def template (spec : Spec) (m : ArtifactSchema.Manifest) (id : Nat) (guardian : Guardian) : Run String := do
  let text := Json.quote
  let port ← need ((guardian.endpoints.head?.bind Verifier.SocketAddress.parse).map (·.port))
    s!"guardian {id} has no valid first endpoint"
  let mut out := "# btc-policy-node configuration template. It holds no secret.\n" ++
    "# Replace each REPLACE-ON-THE-GUARDIAN value on the guardian.\n" ++
    line "protocol_version" (toString m.protocolVersion) ++ line "network" (text m.network) ++
    line "policy_version" (toString m.policyVersion) ++ line "descriptor" (text m.vaultDescriptor) ++
    line "escape_descriptor" (text m.escapeDescriptor) ++
    line "allowlist" (Json.array ((m.hotAllowlist.toList ++ [m.escapeDescriptor]).map text)) ++
    line "coordinator_auth_pubkey" (text m.coordinatorAuthPubkey)
  for name in ["max_derivation_index", "hot_max_per_tx", "hot_max_per_window", "hot_window_secs",
      "refresh_min_interval_secs", "refresh_max_feerate", "escape_coverage_pct", "escape_feerate_floor"] ++
      localNumbers do
    match Json.field spec.policy name with
    | some value => out := out ++ line name (toString (← need (Json.nat value) s!"policy {name} must be a whole number"))
    | none => unless localNumbers.drop 2 |>.contains name do throw s!"policy lacks {name}"
  out := out ++ line "listen_port" (toString port)
  if let some addr := guardian.listenAddr then out := out ++ line "listen_addr" (text addr)
  -- `MAN-35`: the whole budget block, identical in every template, from the ceremony input.
  let budget := spec.pinBudget
  out := out ++ "\n[pin_attempt_budget]\n" ++ line "max_attempts" (toString budget.maxAttempts) ++
    line "window_secs" (toString budget.window) ++
    line "backoff_schedule" (Json.array (budget.backoff.map toString)) ++
    line "lockout_secs" (toString budget.lockout)
  out := out ++ "\n[chain_backend]\n" ++ line "rpc_addr" (text guardian.backend) ++
    line "auth" (text (placeholder "auth"))
  -- `MAN-46` refuses `[read_auth]` under the loopback form.
  if spec.readAuth && !routable guardian.endpoints then throw "read_auth needs routable endpoints: [read_auth] is refused on loopback"
  if spec.readAuth then
    out := out ++ "\n[read_auth]\n" ++ line "bearer_hex" (text (placeholder "bearer_hex"))
  if let some operator := spec.escapeOperator then
    out := out ++ "\n[escape_operator]\n" ++ line "recipient" (toString operator.recipient) ++
      line "endpoint" (text operator.endpoint) ++
      line "credential_hex" (text (placeholder "credential_hex"))
    if let some key := operator.tlsKey then out := out ++ line "tls_pubkey_hex" (text key)
  out := out ++ "\n[channel]\n" ++ line "node_id" (toString id) ++
    line "expected_manifest_hash" (text m.manifestHash) ++ line "max_msg_bytes" (toString m.maxMsgBytes)
  for node in m.nodes do
    out := out ++ "\n[[channel.nodes]]\n" ++ line "node_id" (toString node.nodeId) ++
      line "signing_pubkey" (text node.signingPubkey) ++ line "channel_pubkey" (text node.channelPubkey) ++
      line "channel_endorsement" (text node.channelEndorsement) ++
      line "endpoints" (Json.array (node.endpoints.toList.map text))
  return out

/-- Keys a guardian configuration once held for its keys and PIN slots. The guardian now holds
    them in memory, so a file that names one holds, or held, a secret. -/
def retiredKeys : List String :=
  ["node_key_salt", "node_key_ops", "node_key_mem_kib", "pin_slots", "pin_normal_hash", "pin_duress_hash"]

/-- Refuse retired keys and require the exact placeholder for any credential in a template. -/
def holdsNoSecret (text : String) : Bool :=
  !retiredKeys.any (fun key => (text.splitOn key).length > 1) &&
    ((Node.Toml.parse text.toUTF8).toOption.any (·.isPublic))

def artifactNames : List String :=
  ["manifest.json", "descriptor.txt", "wallet-id.txt", "manifest-hash.txt", "coordinator-auth.pubkey"]

private def artifacts (m : ArtifactSchema.Manifest) (endorsed : Bool) : List (String × String) :=
  [("manifest.json", manifestJson m endorsed), ("descriptor.txt", m.vaultDescriptor ++ "\n"),
   ("wallet-id.txt", m.walletId ++ "\n"), ("manifest-hash.txt", m.manifestHash ++ "\n"),
   ("coordinator-auth.pubkey", m.coordinatorAuthPubkey ++ "\n")]

@[extern "btc_policy_operator_write_artifact"]
private opaque writeArtifact (path : @& String) (bytes : @& ByteArray) : BaseIO Bool := pure false

/-- Every template's text must be a public one before the first file is written. -/
private def checkTemplates (templates : List (String × String)) : Run Unit := do
  for (name, text) in templates do
    unless holdsNoSecret text do
      throw s!"refusing to write {name}: it would hold a secret or a value no configuration can state"

private def publish (directory : System.FilePath) (files : List (String × String)) : Run Unit := do
  for (name, text) in files do
    let path := directory / name
    unless ← writeArtifact path.toString text.toUTF8 do throw s!"cannot write {path}"

/-- `MAN-40`'s reading of a directory: 0 when neither group nor other may write it, 1 when they
    may, 2 when its filesystem keeps no meaningful mode bits, 3 when it cannot be inspected. -/
@[extern "btc_policy_node_directory_namespace"]
opaque directoryNamespace (path : @& String) : BaseIO UInt8 := pure 3

@[extern "btc_policy_operator_seal_publish"]
private opaque publishSeal (stage final : @& String) : BaseIO Bool := pure false

@[extern "btc_policy_operator_create_ceremony_dir"]
private opaque createCeremonyDir (path : @& String) : BaseIO Bool := pure false

/-- `MAN-40`: a directory the ceremony writes into must not be writable by group or other. On a
    filesystem with no meaningful mode bits it goes on only under `--allow-shared-parent`, and the
    lines it returns record the warning and the override for the Operator's audit record. It
    never changes or removes the directory. -/
def checkNamespace (directory : System.FilePath) (allowShared : Bool) : Run (List String) := do
  match ← directoryNamespace directory.toString with
  | 0 => return []
  | 1 => throw s!"{directory} is writable by group or other: another local user could substitute the ceremony's files"
  | 2 =>
    unless allowShared do
      throw (s!"{directory} is on a filesystem with no meaningful mode bits: any local user who can write it " ++
        "could substitute the ceremony's files; rerun with --allow-shared-parent to accept that")
    let warning := s!"warning: {directory} keeps no meaningful mode bits; any local user who can write it could " ++
      "substitute the ceremony's files"
    IO.eprintln warning
    return ["override: --allow-shared-parent"]
  | _ => throw s!"cannot inspect the directory {directory}"

/-- The assembly folder: readable by everyone, written by its owner only (`MAN-40`). -/
private def ownerWritable : IO.FileRight :=
  { user := { read := true, write := true, execution := true },
    group := { read := true, execution := true }, other := { read := true, execution := true } }

/-- Fill the folder this invocation makes at `path`. A refusal on the way removes the folder. -/
private def inNewFolder (path : System.FilePath) (fill : Run Unit) : Run Unit := do
  unless ← createCeremonyDir path.toString do throw s!"cannot create {path}"
  try fill catch reason => do
    attempt (IO.FS.removeDirAll path) s!"cannot remove {path}"
    throw reason

/-- `folder/` names the same folder as `folder`, and only the second has the right parent. -/
private def withoutTrailingSlash (path : System.FilePath) : System.FilePath :=
  match path.toString.toList.reverse.dropWhile (· == '/') with
  | [] => path
  | kept => String.ofList kept.reverse

/-- Round one: the unsigned manifest with its hash, and each member's unsigned template. -/
def assemble (specPath : String) (folder : System.FilePath) (allowShared : Bool := false) : Run String := do
  let out := withoutTrailingSlash folder
  let notes ← checkNamespace (out.parent.getD ".") allowShared
  let specText ← readText specPath
  let spec ← Spec.read specText
  let m ← spec.manifest (spec.guardians.map fun _ => "")
  let templates ← spec.guardians.zipIdx.mapM fun (guardian, id) =>
    return (s!"node-{id}.unsigned.toml", ← template spec m id guardian)
  checkTemplates templates
  inNewFolder out do
    if notes.isEmpty then
      attempt (IO.setAccessRights out ownerWritable) s!"cannot set the mode of {out}"
    publish out (artifacts m false ++ templates ++ [("ceremony.json", specText)])
  return "\n".intercalate (notes ++
    [s!"manifest_hash {m.manifestHash}", s!"wallet_id {m.walletId}",
     s!"assembled {spec.guardians.length} unsigned templates in {folder}"])

def backupIndex (generation : String) (files : List (String × String)) : String :=
  Json.object [("generation", Json.quote generation),
    ("files", Json.object (files.map fun (name, text) => (name, Json.quote (hexEncode (sha256 text.toUTF8)))) "  ")] ++ "\n"

/-- Round two: the endorsed set, verified by the offline verifier's own reader before it is
    published under its final name. -/
def sealSet (assembly : System.FilePath) (allowShared : Bool := false) : Run String := do
  -- `MAN-40`: the assembly folder holds the staging root and `sealed/`.
  let notes ← checkNamespace assembly allowShared
  let spec ← Spec.read (← readText (assembly / "ceremony.json").toString)
  let endorsements ← (List.range spec.guardians.length).mapM fun id =>
    readLine (assembly / s!"endorsement-{id}.txt").toString
  let m ← spec.manifest endorsements
  let templates ← spec.guardians.zipIdx.mapM fun (guardian, id) =>
    return (s!"node-{id}.toml", ← template spec m id guardian)
  checkTemplates templates
  -- `OPS-23` and `WIR-43`: exactly `vault_descriptor` and `network`.
  let backup := Json.object [("vault_descriptor", Json.quote m.vaultDescriptor), ("network", Json.quote m.network)] ++ "\n"
  let files := artifacts m true ++ templates ++ [("descriptor-backup.json", backup)]
  let final := assembly / "sealed"
  if ← final.pathExists then throw s!"{final} exists already"
  -- `MAN-32`: a staging directory of this invocation's own, under a fresh random name. Creating it
  -- fails on any existing path, so a leftover staging directory is never adopted, and only this
  -- invocation ever removes it.
  let some draw ← Node.Secret.randomBytes 16 | throw "no randomness"
  let stage := assembly / s!".sealed-staging-{hexEncode draw}"
  inNewFolder stage do
    publish stage (files ++ [("backup-index.json", backupIndex m.manifestHash files)])
    match ← Verifier.readArtifacts stage with
    | .error refusal => throw s!"the verifier refuses the sealed set: {refusal.code}"
    | .ok _ =>
      if notes.isEmpty then
        attempt (IO.setAccessRights stage ownerWritable) s!"cannot set the mode of {stage}"
      unless ← publishSeal stage.toString final.toString do throw s!"cannot publish {final}"
  return "\n".intercalate (notes ++
    [s!"manifest_hash {m.manifestHash}", s!"sealed {files.length + 1} public files in {final}"])

end Operator.Ceremony
