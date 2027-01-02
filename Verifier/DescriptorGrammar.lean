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

inductive HashKind where
  | sha256 | hash256 | ripemd160 | hash160
  deriving BEq, Repr

def HashKind.name : HashKind → String
  | .sha256 => "sha256"
  | .hash256 => "hash256"
  | .ripemd160 => "ripemd160"
  | .hash160 => "hash160"

def HashKind.width : HashKind → Nat
  | .sha256 | .hash256 => 32
  | .ripemd160 | .hash160 => 20

/-- The wrappers that are neither `v:`, which the vault's template names, nor an alias. -/
inductive Wrapper where
  | a | s | c | d | j | n
  deriving BEq, Repr

inductive Pair where
  | andV | andB | orB | orC | orD | orI
  deriving BEq, Repr

private def Pair.name : Pair → String
  | .andV => "and_v"
  | .andB => "and_b"
  | .orB => "or_b"
  | .orC => "or_c"
  | .orD => "or_d"
  | .orI => "or_i"

/-- The Miniscript of `MAN-39`, and `sortedmulti`. `pk` and `pkh` stand for `c:pk_k` and `c:pk_h`. The
    other aliases exist in the text alone. -/
inductive Script where
  | zero | one
  | pkK (key : Key)
  | pkH (key : Key)
  | pk (key : Key)
  | pkh (key : Key)
  | multi (threshold : Nat) (keys : List Key)
  | sortedmulti (threshold : Nat) (keys : List Key)
  | multiA (threshold : Nat) (keys : List Key)
  | older (lock : Nat)
  | after (lock : Nat)
  | hash (kind : HashKind) (digest : String)
  | verify (child : Script)
  | wrap (wrapper : Wrapper) (child : Script)
  | pair (kind : Pair) (left right : Script)
  | andOr (condition left right : Script)
  | thresh (threshold : Nat) (children : List Script)
  deriving Repr

@[match_pattern] abbrev Script.andV := Script.pair .andV
@[match_pattern] abbrev Script.orI := Script.pair .orI

/-- The leaves of a `tr`, each a tapscript Miniscript. -/
inductive Tree where
  | leaf (script : Script)
  | branch (left right : Tree)
  deriving Repr

inductive Output where
  | bare (script : Script)
  | wpkh (key : Key)
  | wsh (script : Script)
  | shWpkh (key : Key)
  | shWsh (script : Script)
  | shSortedmulti (threshold : Nat) (keys : List Key)
  | tr (key : Key) (tree : Option Tree)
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

private def multisig (most : Nat) : Parser (Nat × List Key) := do
  let threshold ← integer
  let mut keys := #[]
  while (← get).head? == some ',' do
    expect ','
    keys := keys.push (← key)
  expect ')'
  unless 0 < threshold && threshold ≤ keys.size && keys.size ≤ most do unsupported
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

private def hashlock (kind : HashKind) : Parser Script := do
  let text ← take (· != ')')
  expect ')'
  let digest ← lift? (hexDecode text)
  unless digest.size == kind.width do unsupported
  return .hash kind (hexEncode digest)

/-- One wrapper letter. `t`, `l` and `u` stand for a fragment, and `c:pk_k` and `c:pk_h` have their own name. -/
private def wrapped (letter : Char) (child : Script) : Option Script :=
  match letter, child with
  | 'c', .pkK key => some (.pk key)
  | 'c', .pkH key => some (.pkh key)
  | 'v', _ => some (.verify child)
  | 't', _ => some (.andV child .one)
  | 'l', _ => some (.orI .zero child)
  | 'u', _ => some (.orI child .zero)
  | 'a', _ => some (.wrap .a child)
  | 's', _ => some (.wrap .s child)
  | 'c', _ => some (.wrap .c child)
  | 'd', _ => some (.wrap .d child)
  | 'j', _ => some (.wrap .j child)
  | 'n', _ => some (.wrap .n child)
  | _, _ => none

private def script : Nat → Parser Script
  | 0 => unsupported
  | fuel + 1 => do
    let name ← String.toLower <$> take fun c => c.isAlphanum || c == '_'
    if (← get).head? == some ':' then
      expect ':'
      if h : 0 < name.length ∧ name.length ≤ fuel then
        let child ← script (fuel + 1 - name.length)
        return ← lift? (name.toList.foldrM wrapped child)
      else unsupported
    if name == "0" then return .zero
    if name == "1" then return .one
    expect '('
    let next := do
      expect ','
      script fuel
    let two (made : Script → Script → Script) := do
      let left ← script fuel
      let right ← next
      expect ')'
      return made left right
    match name with
    | "pk" => return .pk (← unaryKey)
    | "pkh" => return .pkh (← unaryKey)
    | "pk_k" => return .pkK (← unaryKey)
    | "pk_h" => return .pkH (← unaryKey)
    | "older" | "after" => locktime name
    | "sha256" => hashlock .sha256
    | "hash256" => hashlock .hash256
    | "ripemd160" => hashlock .ripemd160
    | "hash160" => hashlock .hash160
    | "multi" => (fun (threshold, keys) => .multi threshold keys) <$> multisig 20
    | "sortedmulti" => (fun (threshold, keys) => .sortedmulti threshold keys) <$> multisig 20
    | "multi_a" => (fun (threshold, keys) => .multiA threshold keys) <$> multisig 999
    | "and_v" => two .andV
    | "and_b" => two (.pair .andB)
    | "and_n" => two fun left right => .andOr left right .zero
    | "or_b" => two (.pair .orB)
    | "or_c" => two (.pair .orC)
    | "or_d" => two (.pair .orD)
    | "or_i" => two .orI
    | "andor" =>
      let condition ← script fuel
      let left ← next
      let right ← next
      expect ')'
      return .andOr condition left right
    | "thresh" =>
      let threshold ← integer
      let mut children := #[]
      while (← get).head? == some ',' do children := children.push (← next)
      expect ')'
      unless 0 < threshold && threshold ≤ children.size do unsupported
      return .thresh threshold children.toList
    | _ => unsupported
termination_by fuel => fuel

private inductive Base where
  | b | v | k | w
  deriving BEq

/-- Miniscript's correctness type (BIP-379): the basic type and its properties. -/
private structure Kind where
  base : Base
  z : Bool := false
  o : Bool := false
  n : Bool := false
  d : Bool := false
  u : Bool := false

private def Kind.pair (x y : Kind) : Pair → Option Kind
  | .andV => do
    guard (x.base == .v && y.base != .w)
    return { base := y.base, z, o, n, u := y.u }
  | .andB => do
    guard (x.base == .b && y.base == .w)
    return { base := .b, z, o, n, d := x.d && y.d, u := true }
  | .orB => do
    guard (x.base == .b && x.d && y.base == .w && y.d)
    return { base := .b, z, o, d := true, u := true }
  | .orC => do
    guard (x.base == .b && x.d && x.u && y.base == .v)
    return { base := .v, z, o := x.o && y.z }
  | .orD => do
    guard (x.base == .b && x.d && x.u && y.base == .b)
    return { base := .b, z, o := x.o && y.z, d := y.d, u := y.u }
  | .orI => do
    guard (x.base == y.base && x.base != .w)
    return { base := x.base, o := z, d := x.d || y.d, u := x.u && y.u }
where
  z := x.z && y.z
  o := x.z && y.o || y.z && x.o
  n := x.n || x.z && y.n

private def Kind.wrap (x : Kind) (tap : Bool) : Wrapper → Option Kind
  | .a => do guard (x.base == .b); return { base := .w, d := x.d, u := x.u }
  | .s => do guard (x.base == .b && x.o); return { base := .w, d := x.d, u := x.u }
  | .c => do guard (x.base == .k); return { x with base := .b, u := true }
  | .d => do guard (x.base == .v && x.z); return { base := .b, o := true, n := true, d := true, u := tap }
  | .j => do guard (x.base == .b && x.n); return { base := .b, o := x.o, n := true, d := true, u := x.u }
  | .n => do guard (x.base == .b); return { x with u := true }

private def Script.kind (tap : Bool) : Script → Option Kind
  | .zero => some { base := .b, z := true, d := true, u := true }
  | .one => some { base := .b, z := true, u := true }
  | .pkK _ => some { base := .k, o := true, n := true, d := true, u := true }
  | .pkH _ => some { base := .k, n := true, d := true, u := true }
  | .pk _ | .hash .. => some { base := .b, o := true, n := true, d := true, u := true }
  | .pkh _ => some { base := .b, n := true, d := true, u := true }
  | .multi .. => if tap then none else some { base := .b, n := true, d := true, u := true }
  | .multiA .. => if tap then some { base := .b, d := true, u := true } else none
  | .sortedmulti .. => none
  | .older _ | .after _ => some { base := .b, z := true }
  | .verify child => do
    let x ← child.kind tap
    guard (x.base == .b)
    return { base := .v, z := x.z, o := x.o, n := x.n }
  | .wrap wrapper child => do (← child.kind tap).wrap tap wrapper
  | .pair kind left right => do (← left.kind tap).pair (← right.kind tap) kind
  | .andOr condition left right => do
    let x ← condition.kind tap
    let y ← left.kind tap
    let z ← right.kind tap
    guard (x.base == .b && x.d && x.u && y.base == z.base && y.base != .w)
    return { base := y.base, z := x.z && y.z && z.z, u := y.u && z.u, d := z.d,
             o := x.z && y.o && z.o || x.o && y.z && z.z }
  | .thresh _ children => do
    let kinds ← (children.map (·.kind tap)).mapM id
    guard (kinds.zipIdx.all fun (x, index) => x.base == (if index == 0 then .b else .w) && x.d && x.u)
    return { base := .b, d := true, u := true, z := kinds.all (·.z)
             o := kinds.all (fun x => x.z || x.o) && (kinds.filter (!·.z)).length == 1 }

private structure LockKinds where
  absoluteHeight : Bool := false
  absoluteTime : Bool := false
  relativeHeight : Bool := false
  relativeTime : Bool := false

private def LockKinds.either (left right : LockKinds) : LockKinds where
  absoluteHeight := left.absoluteHeight || right.absoluteHeight
  absoluteTime := left.absoluteTime || right.absoluteTime
  relativeHeight := left.relativeHeight || right.relativeHeight
  relativeTime := left.relativeTime || right.relativeTime

/-- Two parts of one way to spend. Bitcoin cannot meet a height and a time of one kind together. -/
private def LockKinds.both (left right : LockKinds) : Option LockKinds := do
  guard !(left.absoluteHeight && right.absoluteTime || left.absoluteTime && right.absoluteHeight ||
    left.relativeHeight && right.relativeTime || left.relativeTime && right.relativeHeight)
  return left.either right

private def Script.lockKinds : Script → Option LockKinds
  | .older lock => some (if lock &&& (2^22) == 0 then { relativeHeight := true }
                         else { relativeTime := true })
  | .after lock => some (if lock < 500000000 then { absoluteHeight := true }
                         else { absoluteTime := true })
  | .verify child | .wrap _ child => child.lockKinds
  | .pair kind left right => do
    let left ← left.lockKinds
    let right ← right.lockKinds
    if kind == .andV || kind == .andB then left.both right else return left.either right
  | .andOr condition left right => do
    return (← (← condition.lockKinds).both (← left.lockKinds)).either (← right.lockKinds)
  | .thresh threshold children => do
    let kinds ← (children.map (·.lockKinds)).mapM id
    if threshold == 1 then return kinds.foldl LockKinds.either {} else kinds.foldlM LockKinds.both {}
  | _ => some {}

private def Script.valid (script : Script) (tap : Bool) : Bool :=
  (script.kind tap).any (·.base == .b) && script.lockKinds.isSome

/-- More than the 32 levels of `MAN-39`, which counts `c:pk_k(K)` as one. -/
private def maxNesting : Nat := 64

private def witnessScript : Parser Script := do
  let inner ← script maxNesting
  expect ')'
  if inner matches .sortedmulti .. || inner.valid false then return inner else unsupported

private def tree : Nat → Parser Tree
  | 0 => unsupported
  | fuel + 1 => do
    if (← get).head? == some '{' then
      expect '{'
      let left ← tree fuel
      expect ','
      let right ← tree fuel
      expect '}'
      return .branch left right
    let leaf ← script (fuel + 1)
    if leaf.valid true then return .leaf leaf else unsupported

private def output : Parser Output := do
  let initial ← get
  match ← functionName with
  | "wpkh" => return .wpkh (← unaryKey)
  | "wsh" => return .wsh (← witnessScript)
  | "tr" =>
    let internal ← key
    if (← get).head? == some ',' then
      expect ','
      let leaves ← tree maxNesting
      expect ')'
      return .tr internal (some leaves)
    expect ')'
    return .tr internal none
  | "sh" =>
    let inner ← match ← functionName with
      | "wpkh" => pure (.shWpkh (← unaryKey))
      | "wsh" => pure (.shWsh (← witnessScript))
      | "sortedmulti" =>
        let (threshold, keys) ← multisig 15
        pure (.shSortedmulti threshold keys)
      | _ => unsupported
    expect ')'
    return inner
  | _ =>
    set initial
    let inner ← script maxNesting
    match inner with
    | .pk _ | .pkh _ => return .bare inner
    | .multi _ keys | .sortedmulti _ keys =>
      if keys.length ≤ 3 then pure (.bare inner) else unsupported
    | _ => unsupported

private def renderMulti (name : String) (threshold : Nat) (keys : List Key) : String :=
  name ++ "(" ++ String.intercalate "," (toString threshold :: keys.map (·.spelling)) ++ ")"

/-- The wrapper letters of an expression, outermost first, and the fragment under them. -/
private def Script.spell : Script → String × String
  | .zero => ("", "0")
  | .one => ("", "1")
  | .pkK key => ("", s!"pk_k({key.spelling})")
  | .pkH key => ("", s!"pk_h({key.spelling})")
  | .pk key => ("", s!"pk({key.spelling})")
  | .pkh key => ("", s!"pkh({key.spelling})")
  | .multi threshold keys => ("", renderMulti "multi" threshold keys)
  | .sortedmulti threshold keys => ("", renderMulti "sortedmulti" threshold keys)
  | .multiA threshold keys => ("", renderMulti "multi_a" threshold keys)
  | .older lock => ("", s!"older({lock})")
  | .after lock => ("", s!"after({lock})")
  | .hash kind digest => ("", s!"{kind.name}({digest})")
  | .verify child => under "v" child.spell
  | .wrap wrapper child => under (match wrapper with
      | .a => "a" | .s => "s" | .c => "c" | .d => "d" | .j => "j" | .n => "n") child.spell
  | .pair .andV child .one => under "t" child.spell
  | .pair .orI child .zero => under "u" child.spell
  | .pair .orI .zero child => under "l" child.spell
  | .pair kind left right => ("", s!"{kind.name}({text left.spell},{text right.spell})")
  | .andOr condition left .zero => ("", s!"and_n({text condition.spell},{text left.spell})")
  | .andOr condition left right =>
    ("", s!"andor({text condition.spell},{text left.spell},{text right.spell})")
  | .thresh threshold children =>
    ("", s!"thresh({",".intercalate (toString threshold :: children.map (text ·.spell))})")
where
  under (letter : String) (spelled : String × String) : String × String := (letter ++ spelled.1, spelled.2)
  text (spelled : String × String) : String :=
    if spelled.1.isEmpty then spelled.2 else spelled.1 ++ ":" ++ spelled.2

private def Script.render (script : Script) : String := Script.spell.text script.spell

private def Tree.render : Tree → String
  | .leaf script => script.render
  | .branch left right => "{" ++ left.render ++ "," ++ right.render ++ "}"

private def Output.render : Output → String
  | .bare script => script.render
  | .wpkh key => s!"wpkh({key.spelling})"
  | .wsh script => s!"wsh({script.render})"
  | .shWpkh key => s!"sh(wpkh({key.spelling}))"
  | .shWsh script => s!"sh(wsh({script.render}))"
  | .shSortedmulti threshold keys => "sh(" ++ renderMulti "sortedmulti" threshold keys ++ ")"
  | .tr key none => s!"tr({key.spelling})"
  | .tr key (some tree) => s!"tr({key.spelling},{tree.render})"

def Script.keys : Script → List Key
  | .pkK key | .pkH key | .pk key | .pkh key => [key]
  | .multi _ keys | .sortedmulti _ keys | .multiA _ keys => keys
  | .zero | .one | .older _ | .after _ | .hash .. => []
  | .verify child | .wrap _ child => child.keys
  | .pair _ left right => left.keys ++ right.keys
  | .andOr condition left right => condition.keys ++ left.keys ++ right.keys
  | .thresh _ children => (children.map (·.keys)).flatten

/-- What a way to spend can need besides a signature. -/
inductive Condition where
  | older (lock : Nat)
  | after (lock : Nat)
  | hash

/-- Whether the script opens for these keys and conditions (`MAN-51`). -/
def Script.opens (holds : Key → Bool) (met : Condition → Bool) : Script → Bool
  | .zero => false
  | .one => true
  | .pkK key | .pkH key | .pk key | .pkh key => holds key
  | .multi threshold keys | .sortedmulti threshold keys | .multiA threshold keys =>
    threshold ≤ keys.countP holds
  | .older lock => met (.older lock)
  | .after lock => met (.after lock)
  | .hash .. => met .hash
  | .verify child | .wrap _ child => child.opens holds met
  | .pair kind left right =>
    if kind == .andV || kind == .andB then left.opens holds met && right.opens holds met
    else left.opens holds met || right.opens holds met
  | .andOr condition left right =>
    condition.opens holds met && left.opens holds met || right.opens holds met
  | .thresh threshold children => threshold ≤ (children.map (·.opens holds met)).count true

/-- Every relative lock in script order. BIP-68's interpretation belongs to the caller. -/
def Script.relativeLocks : Script → List Nat
  | .older lock => [lock]
  | .verify child | .wrap _ child => child.relativeLocks
  | .pair _ left right => left.relativeLocks ++ right.relativeLocks
  | .andOr condition left right => condition.relativeLocks ++ left.relativeLocks ++ right.relativeLocks
  | .thresh _ children => (children.map (·.relativeLocks)).flatten
  | _ => []

/-- The largest argument of an `older`, or 0. -/
def Script.longestWait (script : Script) : Nat := script.relativeLocks.foldl max 0

def Tree.scripts : Tree → List Script
  | .leaf script => [script]
  | .branch left right => left.scripts ++ right.scripts

/-- The scripts beside the one key that an output may name itself. -/
def Output.scripts : Output → List Script
  | .bare script | .wsh script | .shWsh script => [script]
  | .shSortedmulti threshold keys => [.sortedmulti threshold keys]
  | .wpkh _ | .shWpkh _ | .tr _ none => []
  | .tr _ (some tree) => tree.scripts

/-- The key that an output names beside its scripts. -/
def Output.key? : Output → Option Key
  | .wpkh key | .shWpkh key | .tr key _ => some key
  | _ => none

def Output.keys (output : Output) : List Key :=
  output.key?.toList ++ output.scripts.flatMap (·.keys)

def Output.opens (holds : Key → Bool) (met : Condition → Bool) (output : Output) : Bool :=
  output.key?.any holds || output.scripts.any (·.opens holds met)

def Output.relativeLocks (output : Output) : List Nat := output.scripts.flatMap (·.relativeLocks)

/-- `MAN-39`: the expressions on the longest path of the rendering, both ends included. Each
    fragment, wrapper letter and brace pair counts one; keys, integers and hashes count none. -/
def Script.depth : Script → Nat
  | .verify child | .wrap _ child => child.depth + 1
  | .pair _ left right => max left.depth right.depth + 1
  | .andOr condition left right => max condition.depth (max left.depth right.depth) + 1
  | .thresh _ children => (children.map (·.depth)).foldl max 0 + 1
  | _ => 1

def Tree.depth : Tree → Nat
  | .leaf script => script.depth
  | .branch left right => max left.depth right.depth + 1

def Output.depth : Output → Nat
  | .bare script => script.depth
  | .wsh script => script.depth + 1
  | .shWsh script => script.depth + 2
  | .wpkh _ | .tr _ none => 1
  | .shWpkh _ | .shSortedmulti .. => 2
  | .tr _ (some tree) => tree.depth + 1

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
    Except Error Output := do
  let parsed ← parse input cold
  unless parsed.hadChecksum && parsed.canonical == input do throw .notCanonical
  for key in parsed.output.keys do
    if key.isExtended then
      let some extended := decodeExtendedPublicKey key.material | throw .invalidExtendedKey
      unless (Secp.checkPoint extended.key).isOk do throw .invalidPoint
      unless extended.flavor == expected do throw (.wrongFlavor extended.flavor)
    else unless (compressedPoint key.material).isSome do throw .invalidPoint
  return parsed.output

end Verifier.DescriptorGrammar
