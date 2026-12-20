namespace Verifier.RecoverySequence

/-- BIP68 time bit and a nonzero 16-bit unit count imply all other bits are clear. -/
def valid (sequence : Nat) : Bool :=
  0x00400000 < sequence && sequence ≤ 0x0040ffff

theorem valid_iff (sequence : Nat) :
    valid sequence = true ↔ ∃ units, 1 ≤ units ∧ units ≤ 65535 ∧ sequence = 0x00400000 + units := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, _⟩
    exact ⟨sequence - 0x00400000, by omega, by omega, by omega⟩
  · rintro ⟨_, _, _, rfl⟩
    omega

end Verifier.RecoverySequence
