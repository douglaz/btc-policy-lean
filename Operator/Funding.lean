import Operator.Coordinator

/-! `receive`: the vault's one deposit address. -/

namespace Operator.Funding

open Verifier

/-- `OPR-59`: the mark that retires the vault's address. The sealed folder takes no further file (`MAN-33`), so
    the mark lies beside it, under the folder's own name and the start of the wallet id. -/
private def mark (vault : Sealed) : Run System.FilePath := do
  let folder ← attempt (IO.FS.realPath vault.directory) s!"cannot resolve {vault.directory}"
  return s!"{folder}.{String.ofList ((hexEncode vault.vault.walletId).toList.take 16)}.retired"

/-- `OPR-56`: the vault's one address, from the sealed set alone. `retire` marks it as no longer to be used, and
    a marked address is not given again. -/
def receive (vault : Sealed) (retire : Bool) : Run String := do
  let address := renderPayee vault.vault.network vault.script
  let path ← mark vault
  match ← path.symlinkMetadata.toBaseIO with
  | .ok _ => throw s!"the address of this vault is retired, as {path} records: pay nothing to it"
  | .error (.noFileOrDirectory ..) => pure ()
  | .error error => throw s!"cannot tell whether the address of this vault is retired: {path}: {error}"
  unless retire do return address
  writeNew path.toString (Json.object [("record", Json.quote "retired-address"),
    ("written_at", toString (← Coordinator.unixNow)), ("wallet_id", Json.quote (hexEncode vault.vault.walletId)),
    ("network", Json.quote vault.vault.network), ("address", Json.quote address)] ++ "\n")
  return s!"retired {address}\nmarked in {path}: receive gives this address no more"

end Operator.Funding
