prelude
import S25Core.Transaction

namespace S25

/-- A BIP68 time-based relative lock with a nonzero unit count and no other bit set: the one
    form the vault descriptor's `older` holds. -/
def recoveryLock (lock : Nat) : Bool :=
  0x00400000 < lock && lock ≤ 0x0040ffff

/-- The cold Recovery transaction. Version 2 makes the chain enforce the relative lock, and
    every input carries the descriptor's lock as its sequence number: the script's
    `OP_CHECKSEQUENCEVERIFY` accepts no other type and no smaller count. -/
def recoveryTransaction (lock : Nat) (coins : List Outpoint) (outputs : List Output) : Option UnsignedTx :=
  if recoveryLock lock && !coins.isEmpty && !outputs.isEmpty then
    some { version := 2, inputs := coins.map (fun point => ⟨point, lock⟩), outputs }
  else none

end S25
