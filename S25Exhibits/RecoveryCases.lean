prelude
import S25Core.Recovery

namespace S25.Exhibits

/-- Two vault coins under a 64-unit lock leave in one version-2 transaction, and each input
    carries that lock as its sequence number. -/
def recoveryLockOnEveryInput : Bool :=
  let lock := 0x00400040
  let coins : List Outpoint := [⟨7, 0⟩, ⟨9, 1⟩]
  match recoveryTransaction lock coins [⟨[0x00, 0x14], 90000⟩] with
  | some tx => tx.version == 2 && tx.inputs.map (·.point) == coins && tx.inputs.all (·.sequence == lock)
  | none => false

/-- Nothing is composed under a lock the descriptor cannot hold: none, a block count, the bare
    time bit, a count past sixteen bits or the replaceable default. -/
def recoveryLockFormRefused : Bool :=
  [0, 144, 0x00400000, 0x00410000, 0xfffffffd].all fun lock =>
    (recoveryTransaction lock [⟨7, 0⟩] [⟨[0x00, 0x14], 90000⟩]).isNone

end S25.Exhibits
