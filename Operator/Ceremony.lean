import Operator.Coordinator
import Node.Config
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
  /-- The extended key `MAN-47` makes from `parent_pubkey`, under the option alone. -/
  account : Option WalletPolicy.Account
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
  /-- Under the option of `MAN-47`, the user's extended key and the three of the recovery keys. -/
  people : List WalletPolicy.Account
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

/-- Node-local timing a template states, in its order. -/
def localNumbers : List String :=
  ["hold_secs", "max_commitment_age_secs", "combine_slack_secs", "duress_delay_secs", "epsilon_secs",
   "delivery_horizon_secs"]

/-- `MAN-7`: those of them that have a default. -/
private def defaultedNumbers : List String := ["combine_slack_secs", "epsilon_secs", "delivery_horizon_secs"]

/-- `MAN-27`: what a template states for each of `waits` that the input leaves out. -/
def standardWait : Nat := 21600

private def waits : List String := ["hold_secs", "duress_delay_secs"]

/-- A coordinator file holds public values only, so a member it does not know is refused. -/
private def members (value : Value) (known : List String) (what : String) : Run Unit := do
  let .object members := value | throw s!"{what} must be an object"
  for (name, _) in members do
    unless known.contains name do throw s!"{what} has the unknown member {name}"

/-- The descriptor of the member `name`. No refusal of the input repeats the text of a key or a
    descriptor, which can hold a private key given by mistake. -/
private def canonical (name descriptor : String) : Run String :=
  match Verifier.DescriptorGrammar.parse descriptor with
  | .ok parsed => pure parsed.canonical
  | .error _ => throw s!"{name}: the descriptor does not parse"

private def routable (endpoints : List String) : Bool :=
  endpoints.all (Verifier.SocketAddress.form · == some .routable)

/-- `MAN-9` and `MAN-45`: a guardian takes `listen_addr` under the routable form only, as an address
    its listener can bind with the port of its first endpoint. -/
private def checkListenAddr (endpoints : List String) (addr : String) : Run Unit := do
  unless routable endpoints do throw "listen_addr needs routable endpoints: it is refused on loopback"
  let port := (endpoints.head?.bind Verifier.SocketAddress.parse).map (·.port)
  unless (port.bind (Verifier.SocketAddress.bindable addr)).isSome do
    throw "listen_addr must be 0.0.0.0, [::] or a routable IP literal, with the first endpoint's port"

/-- `MAN-47`: the option is all or nothing, so a member of the other form is refused by name. A missing
    one is refused where it is read. -/
private def optional (value : Value) (taken : Bool) (added replaced : List String) : Run Unit := do
  for name in if taken then replaced else added do
    if (Json.field value name).isSome then
      throw (if taken then s!"{name} is refused beside wallet_policy true, which takes {" and ".intercalate added}"
        else s!"{name} is refused without wallet_policy true")

private def account (made : Except WalletPolicy.Fault WalletPolicy.Account) (what : String) :
    Run WalletPolicy.Account :=
  match made with
  | .ok account => pure account
  | .error fault => throw s!"{what}: {fault.reason}"

private def guardian (network : Option String) (value : Value) (position : Nat) : Run Guardian := do
  optional value network.isSome ["parent_pubkey"] []
  members value ["signing_pubkey", "parent_pubkey", "channel_pubkey", "endpoints", "chain_backend", "listen_addr"] "guardian"
  let endpoints ← Json.strings value "endpoints"
  let listenAddr ← Json.optStr value "listen_addr"
  if let some addr := listenAddr then checkListenAddr endpoints addr
  let signing ← Json.str value "signing_pubkey"
  let account ← network.mapM fun network => do
    let what := s!"guardians[{position}] parent_pubkey"
    let parent ← hexBytes (← Json.str value "parent_pubkey") 33 what
    let made ← account (WalletPolicy.guardian (WalletPolicy.flavor network) parent) what
    unless hexEncode made.child == signing do throw s!"{what}: its /0/0 child is another key"
    return made
  return {
    signing, account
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
  -- `WIR-14`: `wallet_policy` and `read_auth` are booleans; omission is false.
  let flag := fun (name : String) => match Json.field value name with
    | none => pure false
    | some (.bool flag) => pure flag
    | some _ => throw s!"{name} must be true or false"
  let hardware ← flag "wallet_policy"
  optional value hardware ["user_xpub", "recovery_xpubs"] ["user_pubkey", "recovery_pubkeys"]
  members value ["network", "wallet_policy", "user_pubkey", "recovery_pubkeys", "user_xpub", "recovery_xpubs", "recovery_timelock", "coordinator_auth_pubkey",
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
  let network ← Json.str value "network"
  let guardians ← (← Json.list value "guardians").zipIdx.mapM fun (entry, position) =>
    guardian (if hardware then some network else none) entry position
  let readAuth ← flag "read_auth"
  let people ← if hardware then do
      let recovery ← Json.strings value "recovery_xpubs"
      let texts := ("user_xpub", ← Json.str value "user_xpub") ::
        recovery.zipIdx.map fun (text, i) => (s!"recovery_xpubs[{i}]", text)
      texts.mapM fun (name, text) => account (WalletPolicy.admit (WalletPolicy.flavor network) text) name
    else pure []
  let definite := people.map (hexEncode ·.child)
  return {
    network, people
    user := ← if hardware then pure (definite.headD "") else Json.str value "user_pubkey"
    recovery := ← if hardware then pure (definite.drop 1) else Json.strings value "recovery_pubkeys"
    lock := ← Json.num value "recovery_timelock"
    coordinator := ← Json.str value "coordinator_auth_pubkey"
    escape := ← canonical "escape_descriptor" (← Json.str value "escape_descriptor")
    allowlist := ← (← Json.strings value "hot_allowlist").zipIdx.mapM fun (text, i) => canonical s!"hot_allowlist[{i}]" text
    policy
    -- MAN-4: node ids follow the signing keys.
    guardians := guardians.mergeSort (·.signing ≤ ·.signing)
    escapeOperator
    readAuth
    pinBudget := ← readPinBudget (Json.field value "pin_attempt_budget") }

/-- Under the option of `MAN-47`, the extended keys in the descriptor's order. Empty without it. -/
def Spec.accounts (spec : Spec) : List WalletPolicy.Account :=
  spec.people.take 1 ++ spec.guardians.filterMap (·.account) ++ spec.people.drop 1

/-- `MAN-48`'s file for this input, which passed its own check, or none without the option. -/
def Spec.walletPolicy (spec : Spec) (template : VaultTemplate) : Run (Option (String × String)) := do
  if spec.accounts.isEmpty then return none
  let name := Artifact.walletPolicy.filename
  let text := WalletPolicy.render template.shape (spec.accounts.map (·.text))
  discard <| withinLimit name (some text.toUTF8)
  match template.accounts spec.network text with
  | .ok _ => return some (name, text)
  | .error refusal => throw s!"refusing to write {name}: {refusal.code}"

def Spec.descriptor (spec : Spec) : Run String := do
  let threshold := (spec.guardians.length + 1) / 2
  let nodes := ",".intercalate (spec.guardians.map (·.signing))
  let body := s!"wsh(or_i(and_v(v:pk({spec.user}),multi({threshold},{nodes}))," ++
    s!"and_v(v:older({spec.lock}),multi(2,{",".intercalate spec.recovery}))))"
  let some checksum := Verifier.descriptorChecksum body | throw "vault descriptor has no checksum"
  return body ++ "#" ++ checksum

/-- The manifest the spec states, sealed with the hash the shared validator computes, and that
    validator's verdict. -/
def Spec.manifest (spec : Spec) (endorsements : List String) : Run (ArtifactSchema.Manifest × Assembly) := do
  -- `MAN-28` refuses an escape descriptor among the Hot ones: leaving it out would hide the mistake.
  if spec.allowlist.contains spec.escape then
    throw "hot_allowlist holds the escape descriptor: a Hot payment would reach the escape wallet"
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
    hotAllowlist := (spec.allowlist.eraseDups.mergeSort (· ≤ ·)).toArray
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
  | .ok checked => return ({ draft with manifestHash := hexEncode checked.manifestHash }, checked)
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

/-- What one template states beyond the manifest: `MAN-7`'s node-local values. -/
structure Local where
  /-- The timing values stated, in `localNumbers` order. -/
  timing : List (String × Nat)
  listenAddr : Option String
  pinBudget : PinBudget
  backend : String
  readAuth : Bool
  escapeOperator : Option EscapeOperator

def Spec.local (spec : Spec) (guardian : Guardian) : Run Local := do
  let mut timing := []
  for name in localNumbers do
    match Json.field spec.policy name with
    | some value => timing := timing ++ [(name, ← need (Json.nat value) s!"policy {name} must be a whole number")]
    | none =>
      if waits.contains name then timing := timing ++ [(name, standardWait)]
      else unless defaultedNumbers.contains name do throw s!"policy lacks {name}"
  -- `MAN-46` refuses `[read_auth]` under the loopback form.
  if spec.readAuth && !routable guardian.endpoints then throw "read_auth needs routable endpoints: [read_auth] is refused on loopback"
  -- `MAN-35`: the whole budget block, identical in every template, from the ceremony input.
  let budget := spec.pinBudget
  return { timing, listenAddr := guardian.listenAddr, pinBudget := budget, backend := guardian.backend
           readAuth := spec.readAuth, escapeOperator := spec.escapeOperator }

/-- `WIR-15`: the one text of a member's template. It holds no secret: each
    `REPLACE-ON-THE-GUARDIAN` value is written on the guardian, whose keys and PIN slots stay in its
    process memory. -/
def template (m : ArtifactSchema.Manifest) (id : Nat) (values : Local) : Run String := do
  let text := Json.quote
  let endpoints := ((m.nodes[id]?).map (·.endpoints.toList)).getD []
  let port ← need ((endpoints.head?.bind Verifier.SocketAddress.parse).map (·.port))
    s!"guardian {id} has no valid first endpoint"
  let budget := values.pinBudget
  let mut out := "# btc-policy-node configuration template. It holds no secret.\n" ++
    "# Replace each REPLACE-ON-THE-GUARDIAN value on the guardian.\n" ++
    line "protocol_version" (toString m.protocolVersion) ++ line "network" (text m.network) ++
    line "policy_version" (toString m.policyVersion) ++ line "descriptor" (text m.vaultDescriptor) ++
    line "escape_descriptor" (text m.escapeDescriptor) ++
    line "allowlist" (Json.array ((m.hotAllowlist.toList ++ [m.escapeDescriptor]).map text)) ++
    line "coordinator_auth_pubkey" (text m.coordinatorAuthPubkey) ++
    line "max_derivation_index" (toString m.maxDerivationIndex) ++
    line "hot_max_per_tx" (toString m.hotMaxPerTx) ++ line "hot_max_per_window" (toString m.hotMaxPerWindow) ++
    line "hot_window_secs" (toString m.hotWindowSecs) ++
    line "refresh_min_interval_secs" (toString m.refreshMinIntervalSecs) ++
    line "refresh_max_feerate" (toString m.refreshMaxFeerate) ++
    line "escape_coverage_pct" (toString m.escapeCoveragePct) ++
    line "escape_feerate_floor" (toString m.escapeFeerateFloor)
  for (name, value) in values.timing do out := out ++ line name (toString value)
  out := out ++ line "listen_port" (toString port)
  if let some addr := values.listenAddr then out := out ++ line "listen_addr" (text addr)
  out := out ++ "\n[pin_attempt_budget]\n" ++ line "max_attempts" (toString budget.maxAttempts) ++
    line "window_secs" (toString budget.window) ++
    line "backoff_schedule" (Json.array (budget.backoff.map toString)) ++
    line "lockout_secs" (toString budget.lockout)
  out := out ++ "\n[chain_backend]\n" ++ line "rpc_addr" (text values.backend) ++
    line "auth" (text (placeholder "auth"))
  if values.readAuth then
    out := out ++ "\n[read_auth]\n" ++ line "bearer_hex" (text (placeholder "bearer_hex"))
  if let some operator := values.escapeOperator then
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

/-- The node-local values a template states. A key of another type is read as absent, so the text
    rendered from these values then differs from the template. -/
private def Local.stated (doc : Node.Toml.Document) : Option Local := do
  let entry := fun (table : Node.Toml.Table) (key : String) =>
    ((table.find? (·.1 == key)).map (·.2) : Option Node.Toml.Value)
  let text := fun (table : Node.Toml.Table) (key : String) => match entry table key with
    | some (.text value) => some value
    | _ => none
  let number := fun (table : Node.Toml.Table) (key : String) => match entry table key with
    | some (.number value) => value.toNat?
    | _ => none
  let budget ← doc.pinBudget
  let backoff ← match entry budget "backoff_schedule" with
    | some (.array values) => values.mapM fun
      | Node.Toml.Value.number value => value.toNat?
      | _ => none
    | _ => none
  let escapeOperator ← match doc.escapeOperator with
    | none => pure none
    | some table => pure (some { endpoint := ← text table "endpoint", recipient := ← number table "recipient"
                                 tlsKey := text table "tls_pubkey_hex" : EscapeOperator })
  return {
    timing := localNumbers.filterMap fun name => (number doc.top name).map (name, ·)
    listenAddr := text doc.top "listen_addr"
    pinBudget := { maxAttempts := ← number budget "max_attempts", window := ← number budget "window_secs"
                   backoff, lockout := ← number budget "lockout_secs" }
    backend := ← text (← doc.chainBackend) "rpc_addr"
    readAuth := doc.readAuth.isSome
    escapeOperator }

/-- `MAN-35`'s template check on the bytes of member `id`'s template against its manifest. The text is
    rendered again from the manifest and the node-local values it states, and must be the same
    bytes, so an empty file, another spelling, another generation and an extra key or comment all
    fail. The guardian's own parser then judges the node-local values. -/
def checkTemplate (m : ArtifactSchema.Manifest) (id : Nat) (bytes : ByteArray) : Run Unit := do
  let fault := fun (reason : Node.Configuration.Error) => reason.diagnostic.2
  if let some reason := Node.Configuration.templateFault bytes then throw (fault reason)
  let doc ← need (Node.Toml.parse bytes).toOption "it does not parse"
  let differs := "it is not the canonical template of this manifest for this member (WIR-15)"
  let values ← need (Local.stated doc) differs
  unless (← template m id values).toUTF8 == bytes do throw differs
  if let .error reason := Node.Configuration.checkTemplate doc then throw (fault reason)

/-- `CHN-8`: the largest federation. -/
def maxGuardians : Nat := 15

def artifactNames : List String :=
  ["manifest.json", "descriptor.txt", "wallet-id.txt", "manifest-hash.txt", "coordinator-auth.pubkey"]

private def artifacts (m : ArtifactSchema.Manifest) (endorsed : Bool) : List (String × String) :=
  [("manifest.json", manifestJson m endorsed), ("descriptor.txt", m.vaultDescriptor ++ "\n"),
   ("wallet-id.txt", m.walletId ++ "\n"), ("manifest-hash.txt", m.manifestHash ++ "\n"),
   ("coordinator-auth.pubkey", m.coordinatorAuthPubkey ++ "\n")]

/-- Every member's template, named `node-<id>` and `suffix`, each checked before the first file is written. -/
private def Spec.templates (spec : Spec) (m : ArtifactSchema.Manifest) (suffix : String) :
    Run (List (String × String)) :=
  spec.guardians.zipIdx.mapM fun (guardian, id) => do
    let name := s!"node-{id}{suffix}"
    let text ← template m id (← spec.local guardian)
    tryCatch (checkTemplate m id text.toUTF8) fun reason => throw s!"refusing to write {name}: {reason}"
    return (name, text)

/-- `MAN-33`: no file over its limit is ever written. -/
private def checkLimits (files : List (String × String)) : Run Unit := do
  for (name, text) in files do discard <| withinLimit name (some text.toUTF8)

private def publish (directory : System.FilePath) (files : List (String × String)) : Run Unit := do
  for (name, text) in files do
    let path := directory / name
    unless ← Node.Secret.writePrivate path.toString text.toUTF8 do throw s!"cannot write {path}"

/-- `MAN-40`'s reading of a directory: 0 when it is this user's and neither group nor other may write
    it, 1 when they may, 2 when its filesystem keeps no meaningful mode bits, 3 when it cannot be
    inspected, 4 when it belongs to another user. -/
@[extern "btc_policy_node_directory_namespace"]
opaque directoryNamespace (path : @& String) : BaseIO UInt8 := pure 3

@[extern "btc_policy_operator_seal_publish"]
private opaque publishSeal (stage final : @& String) : BaseIO Bool := pure false

@[extern "btc_policy_operator_create_ceremony_dir"]
private opaque createCeremonyDir (path : @& String) : BaseIO Bool := pure false

/-- `MAN-40`: a directory the ceremony writes into must be this user's and not writable by group or other. On a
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
  | 4 => throw s!"{directory} belongs to another user, who could substitute the ceremony's files"
  | _ => throw s!"cannot inspect the directory {directory}"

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

/-- `OPR-78`: the default recovery timelock, 180 days. -/
private def defaultLock : Nat := 4224679

/-- A recovery timelock in days, rounded down to hundredths. -/
private def lockDays (lock : Nat) : String :=
  let hundredths := lockSecs lock * 100 / 86400
  let fraction := hundredths % 100
  s!"{hundredths / 100}.{if fraction < 10 then "0" else ""}{fraction} days"

private def lockLine (lock : Nat) : String :=
  s!"recovery timelock: {lockDays lock} ({lock - 0x00400000} units of 512 seconds)"

/-- Seconds since 1970 as a date and a minute of UTC. -/
private def utc (secs : Nat) : String :=
  let date := Std.Time.PlainDate.ofEpochDay (.ofNat (secs / 86400))
  let two := fun (n : Nat) => (if n < 10 then "0" else "") ++ toString n
  s!"{date.year.toInt}-{two date.month.val.toNat}-{two date.day.val.toNat} {two (secs / 3600 % 24)}:{two (secs / 60 % 60)} UTC"

/-- `OPR-79`'s one question, on standard error: the lock that this input seals and what it means for a coin
    confirmed now. Only the exact line that it names goes on. For a lock below the default on mainnet
    that is the lock's own value (`OPR-78`), since a wrapper can send a fixed word, and what is returned
    is the record of it for the assembly folder. -/
private def confirmLock (spec : Spec) : Run (List (String × String)) := do
  let (now, secs) := (← Coordinator.unixNow, lockSecs spec.lock)
  let short := spec.lock < defaultLock
  let typed := short && spec.network == "bitcoin"
  let answer := if !typed then "yes" else if secs < 86400 then s!"{secs} seconds" else lockDays spec.lock
  let shown := s!"{lockLine spec.lock}, raw value {spec.lock}\n" ++
    s!"earliest maturity for coins confirmed now: {utc (now + secs)}\n"
  let warning := if short then s!"WARNING: this is below the default of {lockDays defaultLock}. Once it is over, two " ++
    "recovery keys move a coin without any guardian.\n" else ""
  unless ← Coordinator.write? IO.getStderr s!"{shown}{warning}Type {answer} to confirm:\n" do
    throw "the question about the recovery timelock could not be written: nothing was written"
  unless ← Node.Secret.confirmLine answer do throw "the recovery timelock was not confirmed: nothing was written"
  return if typed then [("timelock-confirmation.txt",
    "The Operator typed the value of a recovery timelock below the default (OPR-78).\n" ++
      s!"typed: {answer}\nat: {utc now}\n{shown}")] else []

/-- `MAN-26`: the escape wallet's custody, on standard error as every warning (`OPR-4`). -/
private def custody : String :=
  "an escape wallet that shares a seed with another wallet of this vault turns duress into theft. " ++
    "It has to be a multisig, with its keys made and kept apart from every other key, each in a different place and " ++
    "none at home. No single key may be able to spend from it, and every way to spend from it has to wait for a " ++
    "relative lock of at least 2016 blocks, about fourteen days (less is allowed on a test network): a coercer who " ++
    "holds you can have whatever you can reach, and " ++
    "the lock gives help the time to come. This program does not check that."

private def clock (secs : Nat) : String :=
  let minutes := secs / 60 % 60
  s!"{secs / 3600} h {if minutes < 10 then "0" else ""}{minutes} min"

/-- What `MAN-29` has the assembly tell the Operator beside `custody`: the two waits and when an alarm
    comes, the duress delay as a ceiling (`DUR-14`) with its floor (`SEC-37`), and the recovery timelock. -/
private def advice (spec : Spec) : List String :=
  let number := fun (name : String) (default : Nat) => ((Json.field spec.policy name).bind Json.nat).getD default
  let duress := number "duress_delay_secs" standardWait
  let hold := number "hold_secs" standardWait
  let epsilon := number "epsilon_secs" 60
  [s!"hold_secs {hold} ({clock hold}) is how long every Hot spend waits. duress_delay_secs {duress} " ++
      s!"({clock duress}) is how long the vault is set to stay quiet after a duress PIN. Contacts who watch the " ++
      "escape wallet learn of coins that arrive there. No sweep is sent before the quiet time is over, and nobody " ++
      "is told when the duress PIN is used. So help comes only after that, and only if the sweep goes through. The ceremony input can set each of the two.",
    s!"duress_delay_secs {duress} is a ceiling, not a guarantee: a Hot spend accepted before the first duress PIN, " ++
      "not yet broadcast and with its fire window still open when the node arms, brings Lockdown forward to its " ++
      s!"fire time less epsilon_secs, or to that moment if later. Without such a spend, and absent a backward " ++
      s!"clock step, Lockdown comes no earlier than {min duress (hold - epsilon)} s after the first duress PIN " ++
      "arrives: the smaller of duress_delay_secs and hold_secs - epsilon_secs.",
    lockLine spec.lock]

/-- Round one: the unsigned manifest with its hash, the independence evidence and each member's
    unsigned template. The whole input is checked first, and nothing is written before the Operator
    confirms the recovery timelock. -/
def assemble (specPath : String) (folder : System.FilePath) (allowShared : Bool := false) : Run String := do
  let out := withoutTrailingSlash folder
  let notes ← checkNamespace (out.parent.getD ".") allowShared
  let specText ← readArtifactText specPath "ceremony.json"
  let spec ← Spec.read specText
  let (m, checked) ← spec.manifest (spec.guardians.map fun _ => "")
  discard <| spec.walletPolicy checked.template
  let independence ← match checked.independence m spec.accounts with
    | .ok report => pure (report.render m.manifestHash)
    | .error refusal => throw s!"the shared validator refuses the assembly: {refusal.code}"
  let files := artifacts m false ++ (← spec.templates m ".unsigned.toml") ++
    [("independence.txt", independence), ("ceremony.json", specText)]
  checkLimits files
  if ← out.pathExists then throw s!"{out} exists already"
  Coordinator.warn custody
  let record ← confirmLock spec
  inNewFolder out (publish out (files ++ record))
  return "\n".intercalate (notes ++
    [s!"manifest_hash {m.manifestHash}", s!"wallet_id {m.walletId}",
     s!"assembled {spec.guardians.length} unsigned templates in {folder}"] ++ advice spec)

def backupIndex (generation : String) (files : List (String × String)) : String :=
  Json.object [("generation", Json.quote generation),
    ("files", Json.object (files.map fun (name, text) => (name, Json.quote (hexEncode (sha256 text.toUTF8)))) "  ")] ++ "\n"

/-- Round two: the endorsed set, verified by the offline verifier's own reader before it is
    published under its final name. -/
def sealSet (assembly : System.FilePath) (allowShared : Bool := false) : Run String := do
  -- `MAN-40`: the assembly folder holds the staging root and `sealed/`.
  let notes ← checkNamespace assembly allowShared
  let spec ← Spec.read (← readArtifactText (assembly / "ceremony.json") "ceremony.json")
  let endorsements ← (List.range spec.guardians.length).mapM fun id => do
    let name := s!"endorsement-{id}.txt"
    return (← readArtifactText (assembly / name) name).trimAscii.toString
  let (m, checked) ← spec.manifest endorsements
  let policy ← spec.walletPolicy checked.template
  -- `OPS-23` and `WIR-43`: exactly `vault_descriptor` and `network`.
  let backup := Json.object [("vault_descriptor", Json.quote m.vaultDescriptor), ("network", Json.quote m.network)] ++ "\n"
  let listed := artifacts m true ++ (← spec.templates m ".toml") ++ [("descriptor-backup.json", backup)] ++ policy.toList
  let files := listed ++ [("backup-index.json", backupIndex m.manifestHash listed)]
  checkLimits files
  let final := assembly / "sealed"
  if ← final.pathExists then throw s!"{final} exists already"
  -- `MAN-32`: a staging directory of this invocation's own, under a fresh random name. Creating it
  -- fails on any existing path, so a leftover staging directory is never adopted, and only this
  -- invocation ever removes it.
  let some draw ← Node.Secret.randomBytes 16 | throw "no randomness"
  let stage := assembly / s!".sealed-staging-{hexEncode draw}"
  inNewFolder stage do
    publish stage files
    match ← Verifier.verifyArtifacts stage with
    | .error refusal => throw s!"the verifier refuses the sealed set: {refusal.code}"
    | .ok _ =>
      unless ← publishSeal stage.toString final.toString do throw s!"cannot publish {final}"
  return "\n".intercalate (notes ++
    [s!"manifest_hash {m.manifestHash}", s!"sealed {files.length} public files in {final}"])

end Operator.Ceremony
