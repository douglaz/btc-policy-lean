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

/-- What a guardian's template shows where the guardian writes a secret of its own. -/
def placeholder (what : String) : String := s!"REPLACE-ON-THE-GUARDIAN:{what}"

private def rpcPlaceholder := placeholder "base64-of-rpcuser:rpcpassword"
private def bearerPlaceholder := placeholder "64-hex-read-credential"
private def escapePlaceholder := placeholder "64-hex-shared-with-the-escape-wallet"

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

private def guardian (value : Value) : Run Guardian := do
  members value ["signing_pubkey", "channel_pubkey", "endpoints", "chain_backend", "listen_addr"] "guardian"
  return {
    signing := ← Json.str value "signing_pubkey"
    channel := ← Json.str value "channel_pubkey"
    endpoints := ← Json.strings value "endpoints"
    backend := ← Json.str value "chain_backend"
    listenAddr := (Json.field value "listen_addr").bind Json.text }

def Spec.read (text : String) : Run Spec := do
  let value ← Json.parse text "ceremony spec"
  members value ["network", "user_pubkey", "recovery_pubkeys", "recovery_timelock", "coordinator_auth_pubkey",
    "escape_descriptor", "hot_allowlist", "policy", "guardians", "escape_operator", "read_auth"] "ceremony spec"
  let policy ← need (Json.field value "policy") "missing member policy"
  members policy (manifestNumbers ++ localNumbers) "policy"
  let escapeOperator ← (Json.field value "escape_operator").mapM fun entry => do
    members entry ["endpoint", "recipient", "tls_pubkey_hex"] "escape_operator"
    return { endpoint := ← Json.str entry "endpoint", recipient := ← Json.num entry "recipient"
             tlsKey := (Json.field entry "tls_pubkey_hex").bind Json.text : EscapeOperator }
  let guardians ← (← Json.list value "guardians").mapM guardian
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
    readAuth := (Json.field value "read_auth").any fun | .bool true => true | _ => false }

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
  let routable := guardian.endpoints.all (Verifier.SocketAddress.form · == some .routable)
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
    match (Json.field spec.policy name).bind Json.nat with
    | some value => out := out ++ line name (toString value)
    | none => unless localNumbers.drop 2 |>.contains name do throw s!"policy lacks {name}"
  out := out ++ line "listen_port" (toString port)
  if let some addr := guardian.listenAddr then out := out ++ line "listen_addr" (text addr)
  out := out ++ "\n[chain_backend]\n" ++ line "rpc_addr" (text guardian.backend) ++
    line "auth" (text rpcPlaceholder)
  if spec.readAuth && routable then
    out := out ++ "\n[read_auth]\n" ++ line "bearer_hex" (text bearerPlaceholder)
  if let some operator := spec.escapeOperator then
    out := out ++ "\n[escape_operator]\n" ++ line "recipient" (toString operator.recipient) ++
      line "endpoint" (text operator.endpoint) ++
      line "credential_hex" (text escapePlaceholder)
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
    match Node.Toml.parse text.toUTF8 with
    | .error _ => false
    | .ok doc =>
      let tables := doc.top :: ([doc.chainBackend, doc.readAuth, doc.escapeOperator, doc.pinBudget,
        doc.channel].filterMap id ++ doc.nodes)
      tables.all fun table => table.all fun (name, value) =>
        let expected := match name with
          | "auth" => some rpcPlaceholder
          | "bearer_hex" => some bearerPlaceholder
          | "credential_hex" => some escapePlaceholder
          | _ => none
        match expected, value with
        | none, _ => true
        | some placeholder, .text actual => actual == placeholder
        | some _, _ => false

def artifactNames : List String :=
  ["manifest.json", "descriptor.txt", "wallet-id.txt", "manifest-hash.txt", "coordinator-auth.pubkey"]

private def artifacts (m : ArtifactSchema.Manifest) (endorsed : Bool) : List (String × String) :=
  [("manifest.json", manifestJson m endorsed), ("descriptor.txt", m.vaultDescriptor ++ "\n"),
   ("wallet-id.txt", m.walletId ++ "\n"), ("manifest-hash.txt", m.manifestHash ++ "\n"),
   ("coordinator-auth.pubkey", m.coordinatorAuthPubkey ++ "\n")]

private def publish (directory : System.FilePath) (files : List (String × String)) : Run Unit := do
  for (name, text) in files do
    if ".toml".toList.reverse.isPrefixOf name.toList.reverse && !holdsNoSecret text then
      throw s!"refusing to write {name}: it would hold a secret"
    writeText (directory / name) text

/-- Round one: the unsigned manifest with its hash, and each member's unsigned template. -/
def assemble (specPath : String) (out : System.FilePath) : Run String := do
  let specText ← readText specPath
  let spec ← Spec.read specText
  let m ← spec.manifest (spec.guardians.map fun _ => "")
  let templates ← spec.guardians.zipIdx.mapM fun (guardian, id) =>
    return (s!"node-{id}.unsigned.toml", ← template spec m id guardian)
  attempt (IO.FS.createDir out) s!"cannot create {out}"
  publish out (artifacts m false ++ templates ++ [("ceremony.json", specText)])
  return s!"manifest_hash {m.manifestHash}\nwallet_id {m.walletId}\nassembled {spec.guardians.length} unsigned templates in {out}"

def backupIndex (generation : String) (files : List (String × String)) : String :=
  Json.object [("generation", Json.quote generation),
    ("files", Json.object (files.map fun (name, text) => (name, Json.quote (hexEncode (sha256 text.toUTF8)))) "  ")] ++ "\n"

/-- Round two: the endorsed set, verified by the offline verifier's own reader before it is
    published under its final name. -/
def sealSet (assembly : System.FilePath) : Run String := do
  let spec ← Spec.read (← readText (assembly / "ceremony.json").toString)
  let endorsements ← (List.range spec.guardians.length).mapM fun id =>
    readLine (assembly / s!"endorsement-{id}.txt").toString
  let m ← spec.manifest endorsements
  let templates ← spec.guardians.zipIdx.mapM fun (guardian, id) =>
    return (s!"node-{id}.toml", ← template spec m id guardian)
  let backup := Json.object [("descriptor", Json.quote m.vaultDescriptor), ("network", Json.quote m.network)] ++ "\n"
  let files := artifacts m true ++ templates ++ [("descriptor-backup.json", backup)]
  let stage := assembly / "sealed.partial"
  let final := assembly / "sealed"
  if ← final.pathExists then throw s!"{final} exists already"
  attempt (IO.FS.createDirAll stage) s!"cannot create {stage}"
  publish stage (files ++ [("backup-index.json", backupIndex m.manifestHash files)])
  match ← Verifier.readArtifacts stage with
  | .error refusal =>
    attempt (IO.FS.removeDirAll stage) "cannot remove the refused set"
    throw s!"the verifier refuses the sealed set: {refusal.code}"
  | .ok _ =>
    attempt (IO.FS.rename stage final) s!"cannot publish {final}"
    return s!"manifest_hash {m.manifestHash}\nsealed {files.length + 1} public files in {final}"

end Operator.Ceremony
