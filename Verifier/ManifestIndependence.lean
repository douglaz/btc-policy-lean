import Verifier.DestinationScript
import Std.Data.HashSet

namespace Verifier.ManifestIndependence

open DescriptorGrammar DestinationScript

inductive Error where
  | descriptor | unranged | fingerprint | derivation | intersection
  deriving Repr

private def parse (text : String) : Except Error Output :=
  (DescriptorGrammar.parse text).map (·.output) |>.mapError (fun _ => .descriptor)

private def inventory (output : Output) (maxIndex : Nat) : Except Error (Std.HashSet String) := do
  let mut points := {}
  for path in expand output do
    for key in output.keys do
      if !key.isExtended then
        points := points.insert key.material
      else
        let some steps := path.steps key | throw .derivation
        let some root := decodeExtendedPublicKey key.material | throw .descriptor
        let mut parent := root
        points := points.insert (hexEncode root.key)
        for step in steps do
          parent ← (parent.deriveChild step).mapError (fun _ => .derivation)
          points := points.insert (hexEncode parent.key)
        if key.wildcard == .hardened then throw .derivation
        if key.wildcard == .unhardened then
          for index in [:min (maxIndex + 1) (2^31)] do
            match parent.deriveChild index.toUInt32 with
            | .ok child => points := points.insert (hexEncode child.key)
            | .error .notDerivable => pure ()
            | .error _ => throw .derivation
  return points

/-- MAN-28 compares available public points over every branch and the entire sealed range.
    A shared origin fingerprint is sufficient for refusal. -/
def check (escape : String) (hot : Array String) (roles : List String) (maxIndex : Nat) :
    Except Error Unit := do
  let escape ← parse escape
  let hot ← hot.mapM parse
  let cosigners := escape.keys
  if cosigners.isEmpty || cosigners.any (fun key =>
      !key.isExtended || key.wildcard != .unhardened || !key.hasOrigin) then
    throw .unranged
  let fingerprints := cosigners.filterMap (fun key => key.origin.map (·.fingerprint))
  let hotOrigins := hot.toList.flatMap (fun output =>
    output.keys.filterMap (fun key => key.origin.map (·.fingerprint)))
  if fingerprints.eraseDups != fingerprints || fingerprints.any hotOrigins.contains then
    throw .fingerprint
  let points ← inventory escape maxIndex
  if roles.any points.contains then throw .intersection
  for output in hot do
    if (← inventory output maxIndex).toList.any points.contains then throw .intersection

end Verifier.ManifestIndependence
