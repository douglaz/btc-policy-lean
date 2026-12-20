prelude
import S25Core.State

namespace S25

def ChainView.ground (v : ChainView) (f : InputFact) : Bool :=
  v.prevouts.any (fun coin => coin.fact == f) || v.watched.contains f

def ChainView.matches (v : ChainView) (facts : List InputFact) : Bool :=
  v.fresh && facts.all v.ground

def CheckedTx.envelope (c : CheckedTx) : EscapeEnvelope :=
  ⟨c.tx.version, c.tx.locktime, c.tx.inputs, c.tx.outputs.map Output.script⟩

def sameClaim (a b : InputFact) : Bool :=
  a.point != b.point || (a.amount == b.amount && a.script == b.script)

def uniquePoints (facts : List InputFact) : List InputFact :=
  facts.foldl (fun acc f => if acc.any (fun seen => seen.point == f.point) then acc else acc ++ [f]) []

def NodeState.selectedMaterials (s : NodeState) : List CheckedTx :=
  s.retainedHistory.accepted.filter (fun c =>
    c.txClass == .escape && s.selectedSlots.any (fun slot => slot.escapeId == c.commitId))

def CheckedTx.parentOutput (parent : CheckedTx) (fact : InputFact) : Bool :=
  parent.txid == fact.point.txid && (parent.tx.outputs.drop fact.point.index).head?.any (fun o =>
    o.amount == fact.amount && o.script == fact.script)

def NodeState.checkedParents (s : NodeState) (member : CheckedTx) : List CheckedTx :=
  s.retainedHistory.accepted.filter (fun parent =>
    parent.txid != member.txid && member.inputFacts.any parent.parentOutput)

/-- `STO-7` work limits for one `DUR-22` lineage proof and one sweep. -/
structure LineageBounds where
  ancestors : Nat
  edges : Nat
  comparisons : Nat
  deriving DecidableEq, BEq, Repr

def LineageBounds.normative : LineageBounds := ⟨256, 16384, 1000000⟩

/-- Proven proper ancestors and the spender edges counted so far. A walk that a
    bound stops is incomplete, and an incomplete walk supplies no exclusion. -/
structure Lineage where
  ancestors : List CheckedTx
  edges : Nat
  complete : Bool
  deriving DecidableEq, BEq, Repr

/-- Each queued item has a txid not seen before, so every step proves one more
    ancestor or stops the walk. -/
def NodeState.lineageWalk (s : NodeState) (bounds : LineageBounds) :
    Nat → List CheckedTx → List Digest → Lineage → Lineage
  | _, [], _, found => found
  | 0, _ :: _, _, found => { found with complete := false }
  | fuel + 1, item :: rest, seen, found =>
    let edges := found.edges + item.inputs.length
    if found.ancestors.length ≥ bounds.ancestors || edges > bounds.edges then
      { found with complete := false }
    else
      let (queue, seen) := (s.checkedParents item).foldl (fun (queue, seen) parent =>
        if seen.contains parent.txid then (queue, seen) else (queue ++ [parent], parent.txid :: seen))
        (rest, seen)
      s.lineageWalk bounds fuel queue seen ⟨found.ancestors ++ [item], edges, true⟩

def NodeState.lineage (s : NodeState) (bounds : LineageBounds) (member : CheckedTx) : Lineage :=
  let start : Lineage := ⟨[], member.inputs.length, member.inputs.length ≤ bounds.edges⟩
  if !start.complete then start else
    let (queue, seen) := (s.checkedParents member).foldl (fun (queue, seen) parent =>
      if seen.contains parent.txid then (queue, seen) else (queue ++ [parent], parent.txid :: seen))
      ([], [member.txid])
    s.lineageWalk bounds (bounds.ancestors + 1) queue seen start

def sharesInput (a b : CheckedTx) : Bool := a.inputs.any b.inputs.contains

/-- Spender-edge conflict between two proven closures. Comparing every edge of
    one closure with every edge of the other costs `la.edges * lb.edges`. -/
def envelopesConflict (a b : CheckedTx) (la lb : Lineage) : Bool :=
  if a.envelope == b.envelope then false else
    sharesInput a b ||
      la.ancestors.any (fun x => x.envelope != b.envelope && sharesInput x b) ||
      lb.ancestors.any (fun y => y.envelope != a.envelope && sharesInput a y) ||
      la.ancestors.any (fun x => lb.ancestors.any (fun y => x.txid != y.txid && sharesInput x y))

/-- A selected record the retirement mask leaves countable. -/
def NodeState.unmasked (s : NodeState) (f : CheckedTx) : Bool :=
  !(s.retainedHistory.retiredEnvelopes.contains f.envelope &&
    !s.effectJournal.rows.any (fun row => row.member.envelope == f.envelope))

/-- Excludes `f` only on a complete proof for both closures within the sweep's
    remaining comparisons. Uncertified pairs stay counted. -/
def NodeState.sweep (s : NodeState) (bounds : LineageBounds) (c : CheckedTx) (lc : Lineage)
    (selected : List CheckedTx) : List CheckedTx :=
  (selected.foldl (fun (kept, budget) f =>
    if !s.unmasked f then (kept, budget) else
      let lf := s.lineage bounds f
      let cost := lc.edges * lf.edges
      if lc.complete && lf.complete && cost ≤ budget && envelopesConflict c f lc lf then
        (kept, budget - cost)
      else (kept ++ [f], budget - cost)) ([], bounds.comparisons)).1

/-- An incomplete target walk excludes nothing, so no other record needs its walk.
    `S25.countableIsSweep` proves this keeps exactly what the sweep keeps. -/
def NodeState.countable (s : NodeState) (bounds : LineageBounds) (c : CheckedTx) (lc : Lineage)
    (selected : List CheckedTx) : List CheckedTx :=
  if lc.complete then s.sweep bounds c lc selected else selected.filter s.unmasked

/-- `H_e`: inputs consumed by proven, authorized proper ancestors, only from a complete walk. -/
def Lineage.consumed (l : Lineage) (v : ChainView) : List Outpoint :=
  if l.complete then (l.ancestors.filter (fun tx => v.activeAuthorized.contains tx.txid)).flatMap CheckedTx.inputs
  else []

def NodeState.protectedValueWith (s : NodeState) (bounds : LineageBounds) (c : CheckedTx) (v : ChainView) :
    Option Nat := do
  if s.retainedHistory.certificateFault ||
      s.retainedHistory.retiredEnvelopes.contains c.envelope || !v.matches c.inputFacts then none
  else
    let selected := s.selectedMaterials
    let lc := s.lineage bounds c
    let countable := s.countable bounds c lc selected
    let restored := uniquePoints (c.inputFacts ++ countable.flatMap CheckedTx.inputFacts)
    let claims := (s.retainedHistory.accepted.flatMap CheckedTx.inputFacts) ++
      (v.prevouts.map Coin.fact) ++ v.watched
    if !restored.all (fun f => claims.all (sameClaim f)) then none else
      let excludedOutputs := selected.filter (fun f => v.matches f.inputFacts)
      let usedByAncestors := lc.consumed v
      let live := (uniquePoints v.watched).filter (fun f =>
        !(restored.any (fun r => r.point == f.point) ||
          excludedOutputs.any (fun tx => tx.parentOutput f) || usedByAncestors.contains f.point))
      let total := inputValue restored + inputValue live
      if total == 0 || total > maxU64 then none else some total

def NodeState.protectedValue (s : NodeState) (c : CheckedTx) (v : ChainView) : Option Nat :=
  s.protectedValueWith LineageBounds.normative c v

def NodeState.escapeCoverageOk (cfg : Config) (s : NodeState) (c : CheckedTx) (v : ChainView) : Bool :=
  (s.protectedValue c v).any (fun amount => amount * cfg.policy.escapeCoverage ≤ c.outflow * 100)

def NodeState.checkRetirement (s : NodeState) (v : ChainView) (e : RetirementCertificate) :
    Option (EscapeEnvelope × RetirementCertificate) := do
  if !e.linked || e.stamp != v.stamp || e.height > e.tipHeight ||
      e.tipHeight - e.height + 1 < 10 || !v.activeAuthorized.contains e.spender then none
  else
    let escape ← s.selectedMaterials.find? (fun tx => tx.commitId == e.member)
    let spender ← s.retainedHistory.accepted.find? (fun tx => tx.txid == e.spender)
    if spender.envelope == escape.envelope || !sharesInput spender escape ||
        s.effectJournal.rows.any (fun row => row.member.envelope == escape.envelope) then none
    else some (escape.envelope, e)

def RetainedHistory.recordCertificate (h : RetainedHistory)
    (entry : EscapeEnvelope × RetirementCertificate) : RetainedHistory :=
  if h.retiredEnvelopes.contains entry.1 then h else
    { h with
      retiredEnvelopes := entry.1 :: h.retiredEnvelopes
      retirementCertificates := entry.2 :: h.retirementCertificates }

def NodeState.retirementPass (s : NodeState) (v : ChainView) : NodeState :=
  if !v.fresh || s.poisoned then s else
    let h := s.retainedHistory
    let fault := h.certificateFault ||
      h.retirementCertificates.any (fun cert => v.removedAnchors.contains cert.anchor)
    let new := v.retirementCertificates.filterMap (s.checkRetirement v)
    let h := new.foldl RetainedHistory.recordCertificate h
    { s with retainedHistory := { h with certificateFault := fault } }

end S25
