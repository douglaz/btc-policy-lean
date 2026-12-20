prelude
import S25Core.Transaction
import Init.Omega

namespace S25

structure Reservation where
  member : Digest
  /-- The amount booked against the window: a Hot spend's `hotCharge`. -/
  charge : Nat
  expiry : Nat
  reservedAt : Nat
  exposed : Bool := false
  deriving DecidableEq, BEq, Repr

def ledgerCharge (entries : List Reservation) : Nat := (entries.map Reservation.charge).sum

theorem filteredChargeLe (entries : List Reservation) (keep : Reservation → Bool) :
    ledgerCharge (entries.filter keep) ≤ ledgerCharge entries := by
  induction entries with
  | nil => simp [ledgerCharge]
  | cons entry rest ih =>
    cases h : keep entry <;> simp [ledgerCharge, h] at ih ⊢ <;> omega

def Reservation.withExposure (r : Reservation) (id : Digest) : Reservation :=
  if r.member == id then { r with exposed := true } else r

theorem exposedKeepsCharge (entries : List Reservation) (id : Digest) :
    ledgerCharge (entries.map (fun r => r.withExposure id)) = ledgerCharge entries := by
  induction entries with
  | nil => rfl
  | cons row rest ih =>
    change (row.withExposure id).charge + ledgerCharge (rest.map (fun r => r.withExposure id)) =
      row.charge + ledgerCharge rest
    rw [ih]
    unfold Reservation.withExposure
    split <;> rfl

structure HotLedger where
  limit : Nat
  rows : List Reservation
  bound : ledgerCharge rows ≤ limit
  deriving DecidableEq, Repr

instance : BEq HotLedger where
  beq a b := a.limit == b.limit && a.rows == b.rows

def HotLedger.empty (limit : Nat) : HotLedger := ⟨limit, [], Nat.zero_le limit⟩

def HotLedger.check (limit : Nat) (rows : List Reservation) : Option HotLedger :=
  if bound : ledgerCharge rows ≤ limit then some ⟨limit, rows, bound⟩ else none

def HotLedger.filter (ledger : HotLedger) (keep : Reservation → Bool) : HotLedger :=
  ⟨ledger.limit, ledger.rows.filter keep, Nat.le_trans (filteredChargeLe ledger.rows keep) ledger.bound⟩

def HotLedger.markExposed (ledger : HotLedger) (id : Digest) : HotLedger :=
  ⟨ledger.limit, ledger.rows.map (fun r => r.withExposure id),
    by rw [exposedKeepsCharge]; exact ledger.bound⟩

end S25
