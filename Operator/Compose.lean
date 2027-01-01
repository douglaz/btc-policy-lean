import Operator.Psbt
import Verifier.Validate

/-! `OPR-38` and `OPR-83`: the price of a Spend and its Escape over one set of coins, and the bounded
    search for the best set. Nothing here reads the chain. -/

namespace Operator.Compose

open Verifier
open Psbt (Coin)

/-- `OPR-83`: at most this many inputs, so that one transaction's partials stay below `NCH-15`'s quota. -/
def inputLimit : Nat := 598

/-- `OPR-35`: the most bytes the full previous transactions of both members may take. -/
def parentLimit : Nat := 64 * 1024 * 1024

/-- The largest count up to `most` that `takes` accepts, where it accepts every smaller one too. -/
def largest (most : Nat) (takes : Nat → Bool) : Nat := Id.run do
  let mut low := 0
  let mut high := most
  while low < high do
    let middle := (low + high + 1) / 2
    if takes middle then low := middle else high := middle - 1
  return low

/-- `OPR-36`: what Bitcoin Core reported after the inventory was accepted, in sat/vB rounded up. -/
structure Fees where
  /-- The estimate or a floor, whichever is highest. -/
  rate : Nat
  /-- What a transaction pays to enter the mempool alone (`DUR-37`). -/
  alone : Nat
  /-- The two floors without the estimate. -/
  floor : Nat
  /-- Whether the rate is the estimate. -/
  estimated : Bool

/-- `DUR-37`'s two delivery forms of the Escape. -/
inductive Form where
  | standalone
  | package
  deriving BEq

/-- One Spend before its coins are chosen. -/
structure Terms where
  vault : LiveVault
  /-- The vault's own script, which the change pays. -/
  script : ByteArray
  destination : ByteArray
  amount : Nat
  escape : ByteArray
  fees : Fees
  /-- The most inputs a member may have, by count, size and wire bytes. -/
  width : Nat
  /-- The change of the resident parent, which every candidate spends. -/
  pending : Option Coin
  /-- Every mature confirmed coin that is live. -/
  coins : List Coin
  /-- The sum of the verified immature coinbases. -/
  young : Nat

def Terms.size (t : Terms) (inputs : Nat) (outputs : List ByteArray) : Nat :=
  finalizedVsize (maximumWitness t.vault.template) inputs outputs

def total (coins : List Coin) : Nat := coins.foldl (· + ·.amount) 0

/-- `OPR-83`'s whole known value: selected or not, mature or not, and the change once. -/
def Terms.known (t : Terms) : Nat := total (t.pending.toList ++ t.coins) + t.young

def Terms.payFee (t : Terms) (inputs : Nat) : Nat := t.fees.rate * t.size inputs [t.destination, t.script]

/-- The Escape's rate: `CHN-20`'s for a standalone one, and for CPFP the sealed floor, the lowest rate
    allowed and so the one that delivers most. -/
def Terms.escapeRate (t : Terms) : Form → Nat
  | .standalone => max t.fees.rate t.vault.escapeFeerateFloor
  | .package => t.vault.escapeFeerateFloor

def Terms.escapeFee (t : Terms) (form : Form) (inputs : Nat) : Nat := t.escapeRate form * t.size inputs [t.escape]

/-- `DUR-37`: a CPFP Escape pays strictly less than a standalone one must, at the smallest size that a
    finalized Escape can have. -/
def Terms.admits (t : Terms) (form : Form) (inputs : Nat) : Bool :=
  form == .standalone ||
    t.escapeFee form inputs < t.fees.alone * finalizedVsize (minimumWitness t.vault.template) inputs [t.escape]

/-- Whether an Escape that delivers `sweep` covers the floor (`OPR-38`). -/
def Terms.covers (t : Terms) (sweep : Nat) : Bool := sweep * 100 ≥ t.known * t.vault.escapeCoveragePct

def paysDust (script : ByteArray) (amount : Nat) : Bool :=
  !S25.aboveDust S25.dustRelayFee ⟨script.data.toList, amount⟩

/-- One candidate input set. -/
structure Pick where
  coins : List Coin := []
  count : Nat := 0
  value : Nat := 0
  /-- The bytes of their full previous transactions. -/
  parents : Nat := 0

def Pick.add (pick : Pick) (coin : Coin) : Pick :=
  ⟨coin :: pick.coins, pick.count + 1, pick.value + coin.amount, pick.parents + coin.parent.size⟩

/-- Whether a set stays within the inputs, the sizes and the bytes of previous transactions in both maps. -/
def Terms.holds (t : Terms) (pick : Pick) : Bool := pick.count ≤ t.width && 2 * pick.parents ≤ parentLimit

def Terms.change (t : Terms) (pick : Pick) : Nat := pick.value - t.amount - t.payFee pick.count

/-- Whether a set pays the exact amount and its fee, with no output below dust. -/
def Terms.pays (t : Terms) (pick : Pick) : Bool :=
  0 < pick.count && t.amount + t.payFee pick.count ≤ pick.value &&
    !paysDust t.destination t.amount && !paysDust t.script (t.change pick)

def Terms.sweep (t : Terms) (form : Form) (pick : Pick) : Nat := pick.value - t.escapeFee form pick.count

/-- Every check of `OPR-83` on one candidate. -/
def Terms.passes (t : Terms) (form : Form) (pick : Pick) : Bool :=
  t.holds pick && t.pays pick && t.payFee pick.count * 100 ≤ 10 * pick.value &&
    t.escapeFee form pick.count * 100 ≤ 10 * pick.value && t.admits form pick.count &&
    !paysDust t.escape (t.sweep form pick) && t.covers (t.sweep form pick)

private def place (coin : Coin) : Nat × Nat := (CoreTransaction.txidNumber coin.txid, coin.vout)

private def comparePlaces (a b : Nat × Nat) : Ordering := (compare a.1 b.1).then (compare a.2 b.2)

/-- `CHN-18`: canonical outpoint order. -/
def canonical (coins : List Coin) : List Coin :=
  ((coins.map fun coin => (place coin, coin)).mergeSort fun a b => (comparePlaces a.1 b.1).isLE).map (·.2)

/-- `OPR-83`'s three walks, each the coins in the order it takes them. -/
def orders (coins : List Coin) : List (List Coin) :=
  let ratio := fun (extra : Nat) (a b : Coin) =>
    compare (b.amount * (a.parent.size + extra)) (a.amount * (b.parent.size + extra))
  let value := fun (a b : Coin) => compare b.amount a.amount
  let sorted := fun (order : Coin → Coin → Ordering) => (canonical coins).mergeSort fun a b => (order a b).isLE
  [sorted fun a b => (value a b).then (compare a.parent.size b.parent.size),
    sorted fun a b => (ratio 0 a b).then (value a b), sorted (ratio 100000)]

/-- Every candidate: the change alone, every prefix of the three walks, and all coins. -/
def Terms.candidates (t : Terms) : List Pick := Id.run do
  let first := t.pending.elim ({} : Pick) ({} : Pick).add
  let mut found := [t.coins.foldl Pick.add first, first]
  for order in orders t.coins do
    let mut pick := first
    for coin in order do
      let next := pick.add coin
      if t.holds next then
        pick := next
        found := next :: found
  return found

/-- Greatest Escape delivery, then more inputs, then the smallest list of outpoints. -/
private def Terms.better (t : Terms) (form : Form) (a b : Pick) : Bool :=
  match (compare (t.sweep form a) (t.sweep form b)).then (compare a.count b.count) with
  | .gt => true
  | .lt => false
  | .eq => ((canonical a.coins).map place).lex ((canonical b.coins).map place) fun a b => (comparePlaces a b).isLT

/-- The most value that each number of inputs can hold, one input first. -/
private def Terms.heaviest (t : Terms) : List Nat :=
  let (_, sums) := (t.pending.toList ++ t.coins.mergeSort fun a b => a.amount ≥ b.amount).foldl
    (fun (sum, sums) coin => (sum + coin.amount, (sum + coin.amount) :: sums)) (0, [])
  sums.reverse

/-- `CHN-34`'s size count: the most inputs of an Escape with one output. -/
def Terms.most (t : Terms) : Nat :=
  largest (maximumVsize / 41) fun inputs => t.size inputs [t.escape] ≤ maximumVsize

/-- The form of the Escape and the coins of the Spend in canonical order, or why there are none. `OPR-38`
    leaves the form open: an Escape goes out alone, unless no set passes every check in that form and one
    does in the other. On mainnet nobody pays for a child (`MAN-42`), so there it goes out alone or not at all. -/
def Terms.choose (t : Terms) : Except String (Form × Pick) := do
  let candidates := t.candidates
  let form : Form := if t.vault.network != "bitcoin" && !candidates.any (t.passes .standalone) &&
    candidates.any (t.passes .package) then .package else .standalone
  let best := (candidates.filter (t.passes form)).foldl (init := none) fun best pick =>
    if best.all (t.better form pick) then some pick else best
  if let some pick := best then return (form, { pick with coins := canonical pick.coins })
  if !candidates.any t.pays then throw "the payment cannot be funded"
  if !t.covers ((item? (t.heaviest.take t.most).reverse 0).getD 0) then throw "no covering set exists"
  throw "this search found no covering set"

/-- What a CPFP child of `size` vB pays so that the parent and it together reach `rate` (`OPR-86`). Beside a
    parent that pays more than that by itself, it still pays the rate for its own size. -/
def childFee (rate parentSize parentFee size : Nat) : Nat := max (rate * (parentSize + size) - parentFee) (rate * size)

end Operator.Compose
