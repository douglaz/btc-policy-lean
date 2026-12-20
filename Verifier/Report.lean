import Verifier.Reader

namespace Verifier

private def unicodeEscape (value : Nat) : String :=
  "\\u" ++ String.ofList ([12, 8, 4, 0].map fun shift =>
    ((value >>> shift) &&& 15).digitChar)

private def quote (text : String) : String := Id.run do
  let mut result := "\""
  for char in text do
    result := match char with
      | '"' => result ++ "\\\""
      | '\\' => result ++ "\\\\"
      | '\x08' => result ++ "\\b"
      | '\x0c' => result ++ "\\f"
      | '\n' => result ++ "\\n"
      | '\r' => result ++ "\\r"
      | '\t' => result ++ "\\t"
      | _ =>
        let value := char.toNat
        if value ≥ 0x20 && value ≤ 0x7e then result.push char
        else if value ≤ 0xffff then result ++ unicodeEscape value
        else
          let offset := value - 0x10000
          result ++ unicodeEscape (0xd800 + offset / 1024) ++ unicodeEscape (0xdc00 + offset % 1024)
  return result.push '"'

private def array (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

private def strings (items : List String) : String :=
  array (items.map quote)

private def object (members : List (String × String)) : String :=
  "{" ++ String.intercalate "," (members.map fun (name, value) => quote name ++ ":" ++ value) ++ "}"

/-- The compact, ordered public report. The caller supplies the final newline. -/
def LiveVault.report (vault : LiveVault) : String :=
  let template := vault.template
  object <| [
    ("wallet_id", quote (hexEncode vault.walletId)),
    ("manifest_hash", quote (hexEncode vault.manifestHash)),
    ("vault_descriptor", quote template.descriptor),
    ("template", object [
      ("user_key", quote template.userKey),
      ("threshold", toString template.threshold),
      ("node_keys", strings template.nodeKeys),
      ("recovery_timelock", toString template.recoveryTimelock),
      ("recovery_keys", strings template.recoveryKeys)]),
    ("allowlist", strings vault.allowlist.toList),
    ("escape_descriptor", quote vault.escapeDescriptor),
    ("max_derivation_index", toString vault.maxDerivationIndex),
    ("hot_max_per_tx", toString vault.hotMaxPerTx),
    ("network", quote vault.network),
    ("escape_feerate_floor", toString vault.escapeFeerateFloor),
    ("escape_coverage_pct", toString vault.escapeCoveragePct),
    ("max_msg_bytes", toString vault.maxMsgBytes.toNat),
    ("policy_version", toString vault.policyVersion),
    ("refresh_min_interval_secs", toString vault.refreshMinIntervalSecs),
    ("refresh_max_feerate", toString vault.refreshMaxFeerate),
    ("coordinator_auth_pubkey", quote vault.coordinatorAuthPubkey),
    ("pinned_endpoints", array (vault.pinnedEndpoints.toList.map fun group => strings group.toList))]

end Verifier
