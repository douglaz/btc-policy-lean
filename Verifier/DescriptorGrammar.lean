import Verifier.Base58
import Verifier.Descriptor
import Verifier.Secp

namespace Verifier.DescriptorGrammar

inductive Error where
  | unsupported
  | repeatedSeparators
  | badChecksum
  | indefinite
  | invalidPoint
  | invalidExtendedKey
  | wrongFlavor (actual : ExtendedKeyFlavor)
  | notCanonical
  | tooDeep
  deriving Repr

structure Child where
  index : UInt32
  hardened : Bool
  deriving Repr

def Child.number (child : Child) : UInt32 :=
  child.index + if child.hardened then 0x80000000 else 0

private def Child.render (child : Child) : String :=
  toString child.index ++ if child.hardened then "'" else ""

inductive Step where
  | child (value : Child)
  | multipath (alternatives : List Child)
  deriving Repr

private def Step.render : Step → String
  | .child value => value.render
  | .multipath choices => "<" ++ String.intercalate ";" (choices.map Child.render) ++ ">"

inductive Wildcard where
  | none | unhardened | hardened
  deriving BEq, Repr

private def Wildcard.render : Wildcard → String
  | .none => ""
  | .unhardened => "/*"
  | .hardened => "/*h"

structure Origin where
  fingerprint : Array UInt8
  path : List Child
  deriving Repr

private def Origin.render (origin : Origin) : String :=
  "[" ++ String.intercalate "/" (hexEncode ⟨origin.fingerprint⟩ :: origin.path.map Child.render) ++ "]"

structure Key where
  spelling : String
  material : String
  isExtended : Bool
  origin : Option Origin
  path : List Step := []
  wildcard : Wildcard := .none
  deriving Repr

def Key.hasOrigin (key : Key) : Bool := key.origin.isSome

def Key.hasPath (key : Key) : Bool := !key.path.isEmpty || key.wildcard != .none

def Key.multipathLength (key : Key) : Option Nat :=
  key.path.findSome? fun
    | .child _ => none
    | .multipath choices => some choices.length

inductive Script where
  | pk (key : Key)
  | pkh (key : Key)
  | multi (threshold : Nat) (keys : List Key)
  | sortedmulti (threshold : Nat) (keys : List Key)
  | older (lock : Nat)
  | after (lock : Nat)
  | verify (child : Script)
  | andV (left right : Script)
  | orI (left right : Script)
  deriving Repr

inductive Output where
  | bare (script : Script)
  | wpkh (key : Key)
  | wsh (script : Script)
  | shWpkh (key : Key)
  | shWsh (script : Script)
  | shSortedmulti (threshold : Nat) (keys : List Key)
  deriving Repr

structure Parsed where
  output : Output
  canonical : String
  hadChecksum : Bool
  deriving Repr

private abbrev Parser := StateT (List Char) (Except Error)

private def unsupported : Parser α := fun _ => .error .unsupported

private def expect (c : Char) : Parser Unit := do
  match ← get with
  | head :: tail => if head == c then set tail else unsupported
  | [] => unsupported

private def take (c : Char → Bool) : Parser String := do
  let input ← get
  let consumed := input.takeWhile c
  set (input.dropWhile c)
  return String.ofList consumed

private def integer : Parser Nat := do
  let value ← take Char.isDigit
  let some n := value.toNat? | unsupported
  return n

private def lift? (result : Option α) : Parser α :=
  match result with
  | some value => pure value
  | none => unsupported

private def component (input : String) : Option Child := do
  let suffix := input.toList.getLast?
  let hardened := suffix == some '\'' || suffix == some 'h'
  let digits := if hardened then (input.dropEnd 1).toString else input
  let value ← digits.toNat?
  guard (value < 2^31)
  return ⟨value.toUInt32, hardened⟩

private def pathComponent (input : String) : Option Step := do
  let chars := input.toList
  if chars.head? == some '<' && chars.getLast? == some '>' then
    let alternatives := (((input.drop 1).dropEnd 1).toString.splitOn ";")
    guard (alternatives.length ≥ 2)
    let choices ← alternatives.mapM component
    let numbers := choices.map Child.number
    guard (numbers.eraseDups == numbers)
    return .multipath choices
  return .child (← component input)

private def originPrefix (spelling : String) : Option (Option Origin × String) := do
  if spelling.toList.head? != some '[' then return (none, spelling)
  let [origin, rest] := (spelling.drop 1).toString.splitOn "]" | none
  let fingerprint :: path := origin.splitOn "/" | none
  let bytes ← hexDecode fingerprint
  guard (bytes.size == 4)
  return (some ⟨bytes.data, ← path.mapM component⟩, rest)

/-- One key expression, with `MAN-39`'s rendering of it. -/
def parseKey (spelling : String) : Option Key := do
  let (origin, rest) ← originPrefix spelling
  let originText := (origin.map Origin.render).getD ""
  let material :: path := rest.splitOn "/" | none
  if let some bytes := hexDecode material then
    if h : bytes.size = 33 then
      let first := bytes[0]'(by omega)
      if first == 2 || first == 3 then
        guard path.isEmpty
        let material := hexEncode bytes
        return { spelling := originText ++ material, material, isExtended := false, origin }
  -- The material is checked by the shared BIP32 decoder before use.
  guard (!material.isEmpty && material.toList.all
    (fun c => "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".contains c))
  let wildcard : Wildcard := match path.getLast? with
    | some "*" => .unhardened
    | some "*h" | some "*'" => .hardened
    | _ => .none
  let steps ← (if wildcard == .none then path else path.dropLast).mapM pathComponent
  guard ((steps.filter fun | .multipath _ => true | _ => false).length ≤ 1)
  return { spelling := originText ++ String.intercalate "/" (material :: steps.map Step.render) ++
             wildcard.render,
           material, isExtended := true, origin, path := steps, wildcard }

private def key : Parser Key := do
  let spelling ← take fun c => c != ')' && c != ',' && c != '('
  lift? (parseKey spelling)

private def functionName : Parser String := do
  let name ← take fun c => c.isAlpha || c == '_'
  expect '('
  return name.toLower

private def multisig : Parser (Nat × List Key) := do
  let threshold ← integer
  let mut keys := #[]
  while (← get).head? == some ',' do
    expect ','
    keys := keys.push (← key)
  expect ')'
  unless 0 < threshold && threshold ≤ keys.size && keys.size ≤ 20 do unsupported
  return (threshold, keys.toList)

private def unaryKey : Parser Key := do
  let argument ← key
  expect ')'
  return argument

private def locktime (name : String) : Parser Script := do
  let lock ← integer
  expect ')'
  unless 0 < lock && lock < 2^31 do unsupported
  return if name == "older" then .older lock else .after lock

private def script : Nat → Parser Script
  | 0 => unsupported
  | fuel + 1 => do
    let name ← take fun c => c.isAlpha || c == '_'
    if (← get).head? == some ':' then
      expect ':'
      match name.toLower with
      | "v" => return .verify (← script fuel)
      | "c" | "vc" =>
        let fragment ← functionName
        let argument ← unaryKey
        let child ← match fragment with
          | "pk_k" => pure (.pk argument)
          | "pk_h" => pure (.pkh argument)
          | _ => unsupported
        return if name.toLower == "vc" then .verify child else child
      | _ => unsupported
    else
      expect '('
      match name.toLower with
      | "pk" => return .pk (← unaryKey)
      | "pkh" => return .pkh (← unaryKey)
      | "older" | "after" => locktime name.toLower
      | "multi" | "sortedmulti" =>
        let (threshold, keys) ← multisig
        return if name.toLower == "multi" then .multi threshold keys else .sortedmulti threshold keys
      | "and_v" | "or_i" =>
        let left ← script fuel
        expect ','
        let right ← script fuel
        expect ')'
        return if name.toLower == "and_v" then .andV left right else .orI left right
      | _ => unsupported

private inductive ScriptType where
  | base
  | verify
  deriving BEq

private def scriptType : Script → Option ScriptType
  | .pk _ | .pkh _ | .multi _ _ | .older _ | .after _ => some .base
  | .sortedmulti _ _ => none
  | .verify child => do
    guard (scriptType child == some .base)
    return .verify
  | .andV left right => do
    guard (scriptType left == some .verify)
    scriptType right
  | .orI left right => do
    let result ← scriptType left
    guard (scriptType right == some result)
    return result

private structure LockKinds where
  absoluteHeight : Bool := false
  absoluteTime : Bool := false
  relativeHeight : Bool := false
  relativeTime : Bool := false

private def LockKinds.combine (left right : LockKinds) : LockKinds where
  absoluteHeight := left.absoluteHeight || right.absoluteHeight
  absoluteTime := left.absoluteTime || right.absoluteTime
  relativeHeight := left.relativeHeight || right.relativeHeight
  relativeTime := left.relativeTime || right.relativeTime

private def LockKinds.compatible (left right : LockKinds) : Bool :=
  !(left.absoluteHeight && right.absoluteTime || left.absoluteTime && right.absoluteHeight ||
    left.relativeHeight && right.relativeTime || left.relativeTime && right.relativeHeight)

private def lockKinds : Script → Option LockKinds
  | .older lock => some (if lock &&& (2^22) == 0 then { relativeHeight := true }
                         else { relativeTime := true })
  | .after lock => some (if lock < 500000000 then { absoluteHeight := true }
                         else { absoluteTime := true })
  | .verify child => lockKinds child
  | .andV left right => do
    let left ← lockKinds left
    let right ← lockKinds right
    guard (left.compatible right)
    return left.combine right
  | .orI left right => LockKinds.combine <$> lockKinds left <*> lockKinds right
  | _ => some {}

private def witnessScript : Parser Script := do
  let inner ← script 32
  expect ')'
  match inner with
  | .sortedmulti _ _ => return inner
  | _ => if scriptType inner == some .base && (lockKinds inner).isSome then pure inner else unsupported

private def output : Parser Output := do
  let initial ← get
  match ← functionName with
  | "wpkh" => return .wpkh (← unaryKey)
  | "wsh" => return .wsh (← witnessScript)
  | "sh" =>
    let inner ← match ← functionName with
      | "wpkh" => pure (.shWpkh (← unaryKey))
      | "wsh" => pure (.shWsh (← witnessScript))
      | "sortedmulti" =>
        let (threshold, keys) ← multisig
        unless keys.length ≤ 15 do unsupported
        pure (.shSortedmulti threshold keys)
      | _ => unsupported
    expect ')'
    return inner
  | _ =>
    set initial
    let inner ← script 32
    match inner with
    | .pk _ | .pkh _ => return .bare inner
    | .multi _ keys | .sortedmulti _ keys =>
      if keys.length ≤ 3 then pure (.bare inner) else unsupported
    | _ => unsupported

private def renderMulti (name : String) (threshold : Nat) (keys : List Key) : String :=
  name ++ "(" ++ String.intercalate "," (toString threshold :: keys.map (·.spelling)) ++ ")"

private def Script.render : Script → String
  | .pk key => s!"pk({key.spelling})"
  | .pkh key => s!"pkh({key.spelling})"
  | .multi threshold keys => renderMulti "multi" threshold keys
  | .sortedmulti threshold keys => renderMulti "sortedmulti" threshold keys
  | .older lock => s!"older({lock})"
  | .after lock => s!"after({lock})"
  | .verify child => "v:" ++ child.render
  | .andV left right => s!"and_v({left.render},{right.render})"
  | .orI left right => s!"or_i({left.render},{right.render})"

private def Output.render : Output → String
  | .bare script => script.render
  | .wpkh key => s!"wpkh({key.spelling})"
  | .wsh script => s!"wsh({script.render})"
  | .shWpkh key => s!"sh(wpkh({key.spelling}))"
  | .shWsh script => s!"sh(wsh({script.render}))"
  | .shSortedmulti threshold keys => "sh(" ++ renderMulti "sortedmulti" threshold keys ++ ")"

def Script.keys : Script → List Key
  | .pk key | .pkh key => [key]
  | .multi _ keys | .sortedmulti _ keys => keys
  | .older _ | .after _ => []
  | .verify child => child.keys
  | .andV left right | .orI left right => left.keys ++ right.keys

/-- Whether these keys can satisfy the script once every lock has passed (`OPR-92`). -/
def Script.satisfied (signed : Key → Bool) : Script → Bool
  | .pk key | .pkh key => signed key
  | .multi threshold keys | .sortedmulti threshold keys => threshold ≤ (keys.filter signed).length
  | .older _ | .after _ => true
  | .verify child => child.satisfied signed
  | .andV left right => left.satisfied signed && right.satisfied signed
  | .orI left right => left.satisfied signed || right.satisfied signed

/-- Every relative lock in script order. BIP-68's interpretation belongs to the caller. -/
def Script.relativeLocks : Script → List Nat
  | .older lock => [lock]
  | .andV left right | .orI left right => left.relativeLocks ++ right.relativeLocks
  | .verify child => child.relativeLocks
  | _ => []

/-- The largest argument of an `older`, or 0. -/
def Script.longestWait : Script → Nat
  | .older lock => lock
  | .verify child => child.longestWait
  | .andV left right | .orI left right => max left.longestWait right.longestWait
  | _ => 0

def Output.keys : Output → List Key
  | .bare script | .wsh script | .shWsh script => script.keys
  | .wpkh key | .shWpkh key => [key]
  | .shSortedmulti _ keys => keys

/-- `MAN-39`: the expressions on the longest path of the rendering, both ends included. Each
    fragment and each wrapper letter counts one; keys and integers count none. -/
def Script.depth : Script → Nat
  | .verify child => child.depth + 1
  | .andV left right | .orI left right => max left.depth right.depth + 1
  | _ => 1

def Output.depth : Output → Nat
  | .bare script => script.depth
  | .wsh script => script.depth + 1
  | .shWsh script => script.depth + 2
  | .wpkh _ => 1
  | .shWpkh _ | .shSortedmulti .. => 2

def maxDepth : Nat := 32

/-- A `cold` parse serves the reader Recovery keeps, which predates `MAN-39`'s depth limit. -/
def parse (input : String) (cold := false) : Except Error Parsed := do
  let (body, hadChecksum) ← match input.splitOn "#" with
    | [body] => pure (body, false)
    | [body, checksum] =>
      if descriptorChecksum body == some checksum then pure (body, true)
      else throw .badChecksum
    | _ => throw .repeatedSeparators
  let (tree, rest) ← output.run body.toList
  unless rest.isEmpty do throw .unsupported
  if let first :: rest := tree.keys.filterMap (·.multipathLength) then
    unless rest.all (· == first) do throw .unsupported
  unless cold || tree.depth ≤ maxDepth do throw .tooDeep
  let normalized := tree.render
  let some checksum := descriptorChecksum normalized | throw .unsupported
  return { output := tree, canonical := normalized ++ "#" ++ checksum, hadChecksum }

def compressedPoint (spelling : String) : Option ByteArray := do
  let bytes ← hexDecode spelling
  guard ((Secp.checkPoint bytes).isOk)
  return bytes

def checkDefinite (parsed : Parsed) : Except Error Unit := do
  for key in parsed.output.keys do
    if key.hasPath then throw .indefinite
    if key.isExtended then
      let some extended := decodeExtendedPublicKey key.material | throw .invalidExtendedKey
      unless (Secp.checkPoint extended.key).isOk do throw .invalidPoint
    else unless (compressedPoint key.material).isSome do throw .invalidPoint

def checkDestination (input : String) (expected : ExtendedKeyFlavor) (cold := false) :
    Except Error Unit := do
  let parsed ← parse input cold
  unless parsed.hadChecksum && parsed.canonical == input do throw .notCanonical
  for key in parsed.output.keys do
    if key.isExtended then
      let some extended := decodeExtendedPublicKey key.material | throw .invalidExtendedKey
      unless (Secp.checkPoint extended.key).isOk do throw .invalidPoint
      unless extended.flavor == expected do throw (.wrongFlavor extended.flavor)
    else unless (compressedPoint key.material).isSome do throw .invalidPoint

end Verifier.DescriptorGrammar
