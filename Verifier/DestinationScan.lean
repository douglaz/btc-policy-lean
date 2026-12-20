import Std.Data.HashSet
import Verifier.DestinationScript

namespace Verifier.DestinationScan

open DestinationScript (Error Path Prepared)

private def scanStop (max : Nat) (wildcard : Bool) : Nat :=
  if wildcard then min (max + 1) 0x80000000 else 1

private structure PathScan where
  prepared : Option Prepared
  stop : Nat
  next : Nat := 0
  scripts : Std.HashSet ByteArray := {}

private def PathScan.start (path : Path) (max : Nat) : Except Error PathScan := do
  return { prepared := ← path.prepare, stop := scanStop max path.wildcard }

/-- Resume from the first unchecked index. A non-derivable child consumes an index. -/
private def PathScan.matchScript (scan : PathScan) (target : ByteArray) :
    Except Error (Bool × PathScan) := do
  let some prepared := scan.prepared | return (false, scan)
  if scan.scripts.contains target then return (true, scan)
  let mut scan := scan
  for index in [scan.next:scan.stop] do
    scan := { scan with next := index + 1 }
    let some script ← prepared.derive index | continue
    scan := { scan with scripts := scan.scripts.insert script }
    if script == target then return (true, scan)
  return (false, scan)

structure Descriptor where
  paths : Array Path
  private cache : Std.HashMap Nat PathScan := {}
  deriving Inhabited

def Descriptor.parse (text : String) : Except Error Descriptor := do
  let parsed ← (DescriptorGrammar.parse text).mapError .descriptor
  return { paths := DestinationScript.expand parsed.output }

def Descriptor.matchScript (descriptor : Descriptor) (max : Nat) (target : ByteArray) :
    Except Error (Bool × Descriptor) := do
  let mut descriptor := descriptor
  for (path, branch) in descriptor.paths.zipIdx do
    let scan ← match descriptor.cache.get? branch with
      | some scan => pure scan
      | none => PathScan.start path max
    let (matched, scan) ← scan.matchScript target
    descriptor := { descriptor with cache := descriptor.cache.insert branch scan }
    if matched then return (true, descriptor)
  return (false, descriptor)

/-- `S25-CHN-5`: what an output script derives from. -/
inductive Kind where
  | vault | escape | hot | unknown
  deriving BEq, Repr

/-- Vault change first, then the escape descriptor before the Hot allowlist. -/
def kindOf (vault : ByteArray) (escape : Descriptor) (hot : Array Descriptor) (max : Nat)
    (target : ByteArray) : Except Error (Kind × Descriptor × Array Descriptor) := do
  if target == vault then return (.vault, escape, hot)
  let (escaped, escape) ← escape.matchScript max target
  if escaped then return (.escape, escape, hot)
  let mut hot := hot
  for index in [:hot.size] do
    if h : index < hot.size then
      let (allowed, updated) ← hot[index].matchScript max target
      hot := hot.set index updated h
      if allowed then return (.hot, escape, hot)
  return (.unknown, escape, hot)

/-- Kinds in output order. The scan stops at the first unknown output, whose
    remaining outputs are left unread. -/
def kinds (vault : ByteArray) (escape : Descriptor) (hot : Array Descriptor) (max : Nat)
    (targets : Array ByteArray) : Except Error (List Kind) := do
  let mut escape := escape
  let mut hot := hot
  let mut found := #[]
  for target in targets do
    let (kind, e, h) ← kindOf vault escape hot max target
    escape := e
    hot := h
    found := found.push kind
    if kind == .unknown then break
  return found.toList

end Verifier.DestinationScan
