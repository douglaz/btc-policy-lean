import Verifier.DescriptorGrammar

/-! `MAN-51`'s reading of the escape wallet's descriptor. -/

namespace Verifier.EscapeWallet

open DescriptorGrammar

/-- The two answers. Either one being yes has mainnet refuse the wallet. -/
structure Answers where
  oneKey : Bool
  noLock : Bool
  deriving BEq, Repr

/-- Whether `older(lock)` waits fourteen days. BIP-68 reads the low 16 bits, in steps of 512 seconds with bit 22 set. -/
def waits (lock : Nat) : Bool :=
  (if lock.testBit 22 then 2363 else 2016) ≤ lock % 2 ^ 16

/-- The keys of one cosigner, which is one key expression as `MAN-39` renders it. -/
def Key.is (cosigner key : Key) : Bool := key.spelling == cosigner.spelling

def answers (output : Output) : Answers where
  oneKey := output.keys.any fun cosigner => output.opens (Key.is cosigner) fun _ => true
  noLock := output.opens (fun _ => true) fun
    | .older lock => !waits lock
    | .after _ | .hash => true

/-- What mainnet says to this wallet: nothing, or its refusal with each answer that is yes. -/
def refusal (output : Output) : Option String :=
  let answers := answers output
  let found := (if answers.oneKey then ["one key alone can spend from it"] else []) ++
    if answers.noLock then ["it can be spent without a relative lock of fourteen days"] else []
  if found.isEmpty then none else some ("mainnet refuses this escape wallet: " ++ ", and ".intercalate found)

private theorem count_mono (f g : Script → Bool) (scripts : List Script)
    (le : ∀ s ∈ scripts, f s = true → g s = true) :
    (scripts.map f).count true ≤ (scripts.map g).count true := by
  simp only [List.count_eq_countP, List.countP_map]
  exact List.countP_mono_left fun s mem h => by simpa using le s mem (by simpa using h)

private theorem opens_met (holds : Key → Bool) (met : Condition → Bool) (script : Script)
    (h : script.opens holds met = true) : script.opens holds (fun _ => true) = true := by
  fun_induction Script.opens holds met script <;> simp_all [Script.opens]
  case case16 left right => exact h.imp left right
  case case17 condition left right => exact h.imp (fun both => ⟨condition both.1, left both.2⟩) right
  case case18 children ih => exact Nat.le_trans h (count_mono _ _ _ ih)

/-- An answer of no to the first question: whatever else is met, no single cosigner opens the descriptor. -/
theorem no_one_key (output : Output) (no : (answers output).oneKey = false)
    (cosigner : Key) (mem : cosigner ∈ output.keys) (met : Condition → Bool) :
    output.opens (Key.is cosigner) met = false := by
  have closed : output.opens (Key.is cosigner) (fun _ => true) = false := by
    simpa using List.any_eq_false.mp no cosigner mem
  simp only [Output.opens, Bool.or_eq_false_iff, List.any_eq_false] at closed ⊢
  exact ⟨closed.1, fun script mem open_ => closed.2 script mem (opens_met _ _ script open_)⟩

end Verifier.EscapeWallet
