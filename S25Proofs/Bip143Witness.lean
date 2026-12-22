import S25Proofs.Bip143

namespace S25

open BtcCodec

/-- A second valid request changes the prevout, sequence, output and script bytes. -/
def otherExampleRequest : SigningRequest :=
  ⟨⟨2, 0, [⟨⟨11, 0⟩, 0xfffffffc⟩], [⟨[82], 949⟩]⟩,
    ⟨⟨11, 0⟩, 1001, 0 :: 32 :: sha256 [82], [82]⟩, 0⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem distinct_signing_premises_inhabited :
    otherExampleRequest.Valid ∧ exampleRequest ≠ otherExampleRequest ∧
      exampleRequest.Separated otherExampleRequest := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · constructor
    · constructor <;> simp [otherExampleRequest, codecTx, codecInput, codecOutput,
        TxIn.WellFormed, OutPoint.WellFormed, TxOut.WellFormed]
    · simp [otherExampleRequest]
    all_goals first | rfl | decide
  · intro h
    have amount : (1000 : Nat) = 1001 := congrArg (fun r => r.fact.amount) h
    omega
  all_goals
    intro equal
    have firstByte := congrArg List.head? equal
    exact False.elim ((by decide +kernel : _ ≠ _) firstByte)

end S25
