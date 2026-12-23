import Verifier.StrictJson

namespace Verifier.ArtifactSchema
open StrictJson (Value)

inductive Error where
  | expectedObject
  | missingMember (name : String)
  | unknownMember (name : String)
  | memberType (name : String)
  deriving Repr

structure Node where
  nodeId : Int
  signingPubkey : String
  channelPubkey : String
  endpoints : Array String
  channelEndorsement : String
  deriving Repr

structure Manifest where
  walletId : String
  vaultDescriptor : String
  manifestHash : String
  coordinatorAuthPubkey : String
  network : String
  escapeDescriptor : String
  hotAllowlist : Array String
  protocolVersion : Int
  t : Int
  n : Int
  recoveryTimelock : Int
  maxMsgBytes : Int
  hotMaxPerTx : Int
  hotMaxPerWindow : Int
  hotWindowSecs : Int
  maxDerivationIndex : Int
  escapeFeerateFloor : Int
  escapeCoveragePct : Int
  policyVersion : Int
  refreshMinIntervalSecs : Int
  refreshMaxFeerate : Int
  nodes : Array Node
  deriving Repr

private abbrev Members := Array (String × Value)

private def object (value : Value) (known : List String) : Except Error Members := do
  let .object members := value | throw .expectedObject
  for (name, _) in members do
    unless known.contains name do throw (.unknownMember name)
  return members

private def member (members : Members) (name : String) : Except Error Value := do
  let some (_, value) := members.find? (fun item => item.1 == name) | throw (.missingMember name)
  return value

private def string (members : Members) (name : String) : Except Error String := do
  let .string value ← member members name | throw (.memberType name)
  return value

private def integer (members : Members) (name : String) (limit : Nat) : Except Error Int := do
  let .number spelling ← member members name | throw (.memberType name)
  let .ok value := StrictJson.integer spelling limit | throw (.memberType name)
  return value

private def array (members : Members) (name : String) : Except Error (Array Value) := do
  let .array values ← member members name | throw (.memberType name)
  return values

private def strings (members : Members) (name : String) : Except Error (Array String) := do
  (← array members name).mapM fun value => do
    let .string text := value | throw (.memberType name)
    return text

inductive Phase where
  | assembly | endorsed
  deriving BEq

private def unsignedString (phase : Phase) (members : Members) (name : String) :
    Except Error String :=
  if phase == .assembly && !members.any (·.1 == name) then pure "" else string members name

private def node (phase : Phase) (limit : Nat) (value : Value) : Except Error Node := do
  let members ← object value ["node_id", "signing_pubkey", "channel_pubkey", "transport_endpoints",
    "channel_endorsement"]
  return {
    nodeId := ← integer members "node_id" limit
    signingPubkey := ← string members "signing_pubkey"
    channelPubkey := ← string members "channel_pubkey"
    endpoints := ← strings members "transport_endpoints"
    channelEndorsement := ← unsignedString phase members "channel_endorsement"
  }

def decode (value : Value) (phase : Phase) (limit := StrictJson.maxInteger) : Except Error Manifest := do
  let keys := [
    "wallet_id", "vault_descriptor", "manifest_hash", "coordinator_auth_pubkey", "network",
    "escape_descriptor", "hot_allowlist", "protocol_version", "t", "n", "recovery_timelock",
    "max_msg_bytes", "hot_max_per_tx", "hot_max_per_window", "hot_window_secs",
    "max_derivation_index", "escape_feerate_floor", "escape_coverage_pct",
    "policy_version", "refresh_min_interval_secs", "refresh_max_feerate", "nodes"]
  let members ← object value keys
  let number := fun name => integer members name limit
  return {
    walletId := ← string members "wallet_id"
    vaultDescriptor := ← string members "vault_descriptor"
    manifestHash := ← unsignedString phase members "manifest_hash"
    coordinatorAuthPubkey := ← string members "coordinator_auth_pubkey"
    network := ← string members "network"
    escapeDescriptor := ← string members "escape_descriptor"
    hotAllowlist := ← strings members "hot_allowlist"
    protocolVersion := ← number "protocol_version"
    t := ← number "t"
    n := ← number "n"
    recoveryTimelock := ← number "recovery_timelock"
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
    nodes := ← (← array members "nodes").mapM (node phase limit)
  }

end Verifier.ArtifactSchema
