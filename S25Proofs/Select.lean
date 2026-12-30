prelude
import S25Core

/-! The holder decision selects by arithmetic on the flag's byte. Each selection is the plain expression
it stands for, so the other proofs read the plain one. -/

namespace S25

theorem selectEq (flag : Bool) (x y : Nat) : select flag x y = if flag then x else y := by
  cases flag
  · have sum : x * 0 + y * 1 = y := by omega
    exact sum
  · have sum : x * 1 + y * 0 = x := by omega
    exact sum

theorem leastEq (x y : Nat) : least x y = min x y := by
  simp only [least, selectEq, decide_eq_true_eq]
  split <;> omega

theorem greatestEq (x y : Nat) : greatest x y = max x y := by
  simp only [greatest, selectEq, decide_eq_true_eq]
  split <;> omega

theorem eitherEq (a b : Bool) : either a b = (a || b) := by
  cases a <;> cases b <;> rfl

theorem pairDuressEq (matching : List HolderIntent) :
    pairDuress matching = matching.any HolderIntent.localDuress := by
  have from_ : ∀ (xs : List HolderIntent) (bit : Bool),
      xs.foldl (fun bit i => either bit i.localDuress) bit = (bit || xs.any HolderIntent.localDuress) := by
    intro xs
    induction xs with
    | nil => intro bit; simp
    | cons i rest ih => intro bit; rw [List.foldl_cons, ih, eitherEq, List.any_cons, Bool.or_assoc]
  simp [pairDuress, from_]

theorem capDeadlineEq (cfg : Config) (now deadline : Nat) (c : Candidate) :
    c.capDeadline cfg now deadline =
      if c.inHotDomain cfg now then min deadline (c.fireAt - cfg.policy.epsilon) else deadline := by
  simp only [Candidate.capDeadline, leastEq]

theorem computeDeadlineEq (cfg : Config) (s : NodeState) (now : Nat) (matching : List HolderIntent) :
    s.computeDeadline cfg now matching =
      max (s.candidates.foldl (Candidate.capDeadline cfg (max s.ratchet now))
        (matching.foldl (fun t i => if i.localDuress then min t i.firstSeen else t) (max s.ratchet now) +
          cfg.policy.duressDelay)) now := by
  simp only [NodeState.computeDeadline, greatestEq, selectEq, leastEq]

theorem holderDecisionEq (cfg : Config) (s : NodeState) (now : Nat) (i : HolderIntent) :
    s.holderDecision cfg now i =
      let duress := (s.matchingIntents i).any HolderIntent.localDuress
      let computed := s.computeDeadline cfg now (s.matchingIntents i)
      let deadline := if s.armed then max (min s.overlayDeadline computed) now else computed
      let candidates :=
        match i.boundPair with
        | some (hot, escape) =>
          if i.localAccepted && (s.pair hot escape).isSome then
            s.candidates.map (fun c => if c.id == hot || c.id == escape then { c with opened := true } else c)
          else s.candidates
        | none => s.candidates
      let slots := s.selectedSlots.map (fun slot =>
        if i.boundPair.any (fun pair => pair.2 == slot.escapeId) then
          { slot with duress := slot.duress || duress }
        else slot)
      let next := { s with
        armed := s.armed || duress
        ratchet := max s.ratchet now
        overlayDeadline := deadline
        selectedSlots := slots
        candidates }
      (next.refreshWindows cfg).putIntent { i.retire with committed := true } := by
  simp only [NodeState.holderDecision, pairDuressEq, eitherEq, greatestEq, leastEq, selectEq]
  rfl

end S25
