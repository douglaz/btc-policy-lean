import Operator.Compose

/-! `OPR-85`: what a Spend's display cannot show. The help text carries the whole list, and each Spend
    the items that apply to it. -/

namespace Operator.Notice

private def once : String := "The change counts once for the roots its parent spent."

private def counted : String :=
  "Mature confirmed coins left out and verified immature coinbases still count in the floor."

private def later : String :=
  "Coins left out can later be spent by a Spend, moved by an eligible refresh, or spent through Recovery after their timelock."

private def watched (causes : String) : String :=
  s!"The watch reads only the payment's change. A null is inconclusive ({causes}) and never permits reissue."

private def otherCauses : String := "payment never appeared, another input spent, or the change already spent"

def items : List String := [
  "Each coin is read individually at the same tip; the reads do not prove the coins were live together.",
  "One pending parent only; a second pending parent and change of unconfirmed change are refused.",
  "While a parent is pending, its change is required in the payment and the paired Escape, even when the confirmed " ++
    "coins alone would suffice. If the parent confirms, the signed pair stays valid. If it is replaced, evicted or " ++
    "conflicted, neither can confirm unless that exact change output becomes available again.",
  "A bounded search can miss a covering set that exists. \"This search found no covering set\", \"no covering set " ++
    "exists\", an exhausted budget and \"the payment cannot be funded\" are different outcomes.",
  s!"{counted} {once} {later}",
  "While the parent is unconfirmed, a node can assemble the payment only if it accepted the parent itself.",
  "A deposit that confirms after signing can raise a node's floor and leave the Escape unreleasable.",
  "If the change stays unavailable through the sweep window, the Escape misses it. Armed nodes still enter Lockdown, " ++
    "the payment can keep its slot and Hot booking, released shares stay usable if the exact input returns, and the " ++
    "wallet cannot broadcast the parent.",
  watched s!"parent gone, {otherCauses}",
  "The payment carries one Escape at one signed fee, standalone or CPFP, and nothing raises that fee later. A CPFP " ++
    "Escape needs the escape wallet to build and submit its child before it can confirm.",
  "A node can release an ordinary Hot share and still be unable to assemble. A full quorum can complete the exact " ++
    "signed transaction, and an exposed Hot booking is not refunded at collection.",
  "A node's retained accounting can already set a higher floor than the wallet's at signing, with no later deposit, " ++
    "so a passing preview does not guarantee an emergency exit.",
  "Unconfirmed deposits are outside the wallet's inventory and are never spent or counted until they confirm.",
  "Refusals name no coin. Reconcile independently; an input record from an earlier Spend can help, and a refused " ++
    "attempt writes none.",
  "A Spend is refused with the budget reason whenever more than 1 024 confirmed coins are at the vault address, " ++
    "whatever the amount. Anyone who knows the vault address can cause this, for example with 1 025 deposits of 546 " ++
    "sat (559 650 sat).",
  "The pending parent is proved vault-authorized by user and quorum signatures, not proved to be one this " ++
    "coordinator requested.",
  "After the parent confirms, a node may still count the parent's own Escape and withhold its share for a new Escape " ++
    "that leaves the former change out. A node stops counting that Escape only after the parent has at least ten " ++
    "confirmations at the node's own tip, and never if the node released a share of it; the wallet cannot see either " ++
    "condition, so no wait makes a new Escape certain to be released.",
  "Nothing this program sends can replace a resident Hot payment or raise its fee.",
  "While a payment over pending change is resident, the next Spend is refused; this lasts until the first parent " ++
    "confirms, or the first parent or that payment leaves the mempool, with no protocol time bound. During the Hold " ++
    "the payment is not resident and this does not apply."]

/-- The whole list, numbered as the specification numbers it. -/
def help : String :=
  "\n".intercalate (items.zipIdx.map fun (text, index) => s!"  {index + 1}. {text}")

/-- What the final bracket, the parent's proof and the selection say of one Spend. -/
structure Facts where
  /-- The coins that were read as unspent, the change of the parent included. -/
  reads : Nat
  pending : Bool
  /-- The mature coins left out: how many, and their sum. -/
  left : Nat × Nat
  /-- The verified immature coinbases: how many, and their sum. -/
  young : Nat × Nat
  form : Compose.Form
  escapeFee : Nat
  childFee : Nat
  /-- A coin left out is the change of a young vault payment. -/
  former : Bool

def Facts.text (facts : Facts) : String :=
  let uncounted := facts.left.1 + facts.young.1 != 0
  let applies := fun (number : Nat) =>
    if number == 1 then 2 ≤ facts.reads
    else if [2, 3, 6, 8, 16, 19].contains number then facts.pending
    else if number == 5 then uncounted || facts.pending
    else if number == 17 then facts.former
    else [4, 7, 9, 10, 11, 12, 13].contains number
  let shown := fun (number : Nat) (text : String) =>
    if number == 5 then
      " ".intercalate ((if uncounted then [counted, s!"Left out: {facts.left.1} mature coin(s), {facts.left.2} sat. " ++
          s!"Immature: {facts.young.1} coin(s), {facts.young.2} sat.", later] else []) ++
        if facts.pending then ["This wallet's floor counts the change once for the roots its parent spent."] else [])
    else if number == 9 && !facts.pending then watched otherCauses
    else if number == 10 then text ++ match facts.form with
      | .standalone => s!" This Escape is standalone and pays {facts.escapeFee} sat."
      | .package => s!" This Escape is CPFP and pays {facts.escapeFee} sat; its child needs about {facts.childFee} sat."
    else text
  let lines := (items.zipIdx.filter fun (_, index) => applies (index + 1)).map fun (text, index) =>
    s!"- {shown (index + 1) text}\n"
  "what this display does not show:\n" ++ String.join lines

end Operator.Notice
