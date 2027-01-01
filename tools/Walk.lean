import Lean
import Main

open Lean Elab Command

private def checkedModule (moduleName : Name) : Bool :=
  moduleName == `Main || (`Verifier).isPrefixOf moduleName ||
    (`S25Core).isPrefixOf moduleName || (`BtcCodec).isPrefixOf moduleName ||
    (`Node).isPrefixOf moduleName || (`Operator).isPrefixOf moduleName

private def allowedExtern (moduleName name : Name) (data : ExternAttrData) : Bool :=
  match moduleName, privateToUserName name, data.entries with
    | `Verifier.Secp, `Verifier.Secp.checkPointNative, [.standard `all "verifier_secp_check_point"]
    | `Verifier.Secp, `Verifier.Secp.checkSignatureNative, [.standard `all "verifier_secp_check_signature"]
    | `Verifier.Secp, `Verifier.Secp.verifyNative, [.standard `all "verifier_secp_verify"]
    | `Verifier.Secp, `Verifier.Secp.tweakAddNative, [.standard `all "verifier_secp_tweak_add"]
    | `Node.Secret, `Node.Secret.wipe, [.standard `all "btc_policy_node_wipe_bytes"]
    | `Node.Secret, `Node.Secret.loadKey, [.standard `all "btc_policy_node_key_load"]
    | `Node.Secret, `Node.Secret.generateKey, [.standard `all "btc_policy_node_key_generate"]
    | `Node.Secret, `Node.Secret.advanceKey, [.standard `all "btc_policy_node_key_advance"]
    | `Node.Secret, `Node.Secret.signDigest, [.standard `all "btc_policy_node_key_sign"]
    | `Node.Secret, `Node.Secret.signShare, [.standard `all "btc_policy_node_sign_share"]
    | `Node.Secret, `Node.Secret.verifyShare, [.standard `all "btc_policy_node_verify_share"]
    | `Node.Secret, `Node.Secret.verifySignatureNative, [.standard `all "btc_policy_node_verify_signature"]
    | `Node.Secret, `Node.Secret.publicKey, [.standard `all "btc_policy_node_key_public"]
    | `Node.Secret, `Node.Secret.channelKey, [.standard `all "btc_policy_node_key_channel"]
    | `Node.Secret, `Node.Secret.randomBytes, [.standard `all "btc_policy_node_random_bytes"]
    | `Node.Secret, `Node.Secret.createSlots, [.standard `all "btc_policy_node_slots_create"]
    | `Node.Secret, `Node.Secret.putSlot, [.standard `all "btc_policy_node_slots_put"]
    | `Node.Secret, `Node.Secret.slotSalt, [.standard `all "btc_policy_node_slots_salt"]
    | `Node.Secret, `Node.Secret.readSlot, [.standard `all "btc_policy_node_slots_read"]
    | `Node.Secret, `Node.Secret.slotsHold, [.standard `all "btc_policy_node_slots_holds"]
    | `Node.Secret, `Node.Secret.wipeSlots, [.standard `all "btc_policy_node_slots_wipe"]
    | `Node.Secret, `Node.Secret.hardenProcess, [.standard `all "btc_policy_node_harden_process"]
    | `Node.Secret, `Node.Secret.createPrivate, [.standard `all "btc_policy_node_create_private"]
    | `Node.Secret, `Node.Secret.writePrivate, [.standard `all "btc_policy_node_write_private"]
    | `Node.Secret, `Node.Secret.readSecretFile, [.standard `all "btc_policy_node_read_secret_file"]
    | `Node.Poison, `Node.Poison.newCell, [.standard `all "btc_policy_node_guard_create"]
    | `Node.Poison, `Node.Poison.readCell, [.standard `all "btc_policy_node_guard_read"]
    | `Node.Poison, `Node.Poison.closeCell, [.standard `all "btc_policy_node_guard_close"]
    | `Node.Poison, `Node.Poison.tickCell, [.standard `all "btc_policy_node_guard_heartbeat"]
    | `Node.Poison, `Node.Poison.compareCell, [.standard `all "btc_policy_node_guard_compare"]
    | `Node.Poison, `Node.Poison.walletCell, [.standard `all "btc_policy_node_guard_wallet"]
    | `Node.Poison, `Node.Poison.severCell, [.standard `all "btc_policy_node_guard_sever"]
    | `Node.Poison, `Node.Poison.openLink, [.standard `all "btc_policy_node_link_open"]
    | `Node.Poison, `Node.Poison.dialLink, [.standard `all "btc_policy_node_link_dial"]
    | `Node.Http, `Node.Http.Link.begin, [.standard `all "btc_policy_node_link_begin"]
    | `Node.Http, `Node.Http.Link.finish, [.standard `all "btc_policy_node_link_finish"]
    | `Node.Http, `Node.Http.Link.fillLocked, [.standard `all "btc_policy_node_link_fill_locked"]
    | `Node.Http, `Node.Http.Link.recv, [.standard `all "btc_policy_node_link_recv"]
    | `Node.Http, `Node.Http.Link.close, [.standard `all "btc_policy_node_link_close"]
    | `Node.Http, `Node.Http.Link.localAddress, [.standard `all "btc_policy_node_link_local"]
    | `Node.Http, `Node.Http.Link.source, [.standard `all "btc_policy_node_link_source"]
    | `Node.Http, `Node.Http.resolveHost, [.standard `all "btc_policy_node_resolve"]
    | `Node.Http, `Node.Http.Link.arm, [.standard `all "btc_policy_node_link_arm"]
    | `Node.Http, `Node.Http.Link.admit, [.standard `all "btc_policy_node_link_admit"]
    | `Node.Http, `Node.Http.Link.reply, [.standard `all "btc_policy_node_link_reply"]
    | `Node.Http, `Node.Http.Tls.create, [.standard `all "btc_policy_node_tls_create"]
    | `Node.Http, `Node.Http.Tls.classify, [.standard `all "btc_policy_node_tls_classify"]
    | `Node.Http, `Node.Http.Tls.unbound, [.standard `all "btc_policy_node_tls_unbound"]
    | `Node.Http, `Node.Http.Tls.seedPublic, [.standard `all "btc_policy_node_tls_public"]
    | `Node.Http, `Node.Http.Link.answer, [.standard `all "btc_policy_node_link_answer"]
    | `Node.Http, `Node.Http.Listener.bind, [.standard `all "btc_policy_node_tls_listen"]
    | `Node.Http, `Node.Http.Listener.accept, [.standard `all "btc_policy_node_tls_accept"]
    | `Node.Secret, `Node.Secret.readSecretLine, [.standard `all "btc_policy_node_read_secret_line"]
    | `Node.Secret, `Node.Secret.confirmLine, [.standard `all "btc_policy_node_confirm_line"]
    | `Node.Secret, `Node.Secret.readPinLines, [.standard `all "btc_policy_node_read_pin_lines"]
    | `Node.Poison, `Node.Poison.openAddress, [.standard `all "btc_policy_node_link_address"]
    | `Node.Http, `Node.Http.Tls.withProof, [.standard `all "btc_policy_node_tls_with_proof"]
    | `Node.Http, `Node.Http.Link.presented, [.standard `all "btc_policy_node_link_presented"]
    | `Node.Http, `Node.Http.Listener.pending, [.standard `all "btc_policy_node_listener_pending"]
    | `Node.Http, `Node.Http.Link.armFromArrival, [.standard `all "btc_policy_node_link_arm_from_arrival"]
    | `Node.Http, `Node.Http.Link.deadlinePassed, [.standard `all "btc_policy_node_link_deadline_passed"]
    | `Node.Secret, `Node.Secret.verifyCompact, [.standard `all "btc_policy_node_verify_compact"]
    | `Node.Secret, `Node.Secret.lockBytes, [.standard `all "btc_policy_node_lock_bytes"]
    | `Node.Secret, `Node.Secret.Locked.allocate, [.standard `all "btc_policy_node_locked_allocate"]
    | `Node.Secret, `Node.Secret.Locked.view, [.standard `all "btc_policy_node_locked_view"]
    | `Node.Secret, `Node.Secret.Locked.keep, [.standard `all "btc_policy_node_locked_keep"]
    | `Node.Secret, `Node.Secret.Locked.put, [.standard `all "btc_policy_node_locked_put"]
    | `Node.Secret, `Node.Secret.Locked.copyFrom, [.standard `all "btc_policy_node_locked_copy_from"]
    | `Node.Secret, `Node.Secret.Locked.copy, [.standard `all "btc_policy_node_locked_copy"]
    | `Node.Secret, `Node.Secret.Locked.wipe, [.standard `all "btc_policy_node_locked_wipe"]
    | `Node.Secret, `Node.Secret.Locked.equal, [.standard `all "btc_policy_node_locked_equal"]
    | `Node.Secret, `Node.Secret.readLockedLine, [.standard `all "btc_policy_node_read_locked_line"]
    | `Node.Secret, `Node.Secret.pairingOutput, [.standard `all "btc_policy_node_pairing_output"]
    | `Node.Secret, `Node.Secret.watchInterrupt, [.standard `all "btc_policy_node_watch_interrupt"]
    | `Node.Secret, `Node.Secret.interrupted, [.standard `all "btc_policy_node_interrupted"]
    | `Node.Secret, `Node.Secret.readSetupInput, [.standard `all "btc_policy_node_read_setup_input"]
    | `Node.Secret, `Node.Secret.pathAbsent, [.standard `all "btc_policy_node_path_absent"]
    | `Node.Secret, `Node.Secret.abortOnPanic, [.standard `all "btc_policy_node_abort_on_panic"]
    | `Operator.Watch, `Operator.Watch.killHook, [.standard `all "btc_policy_operator_kill_hook"]
    | `Operator.Watch, `Operator.Watch.isolateHook, [.standard `all "btc_policy_operator_isolate_hook"]
    | `Operator.WatchMemory, `Operator.Watch.syncPath, [.standard `all "btc_policy_operator_sync_path"]
    | `Operator.Ceremony, `Operator.Ceremony.publishSeal, [.standard `all "btc_policy_operator_seal_publish"]
    | `Operator.Ceremony, `Operator.Ceremony.createCeremonyDir,
        [.standard `all "btc_policy_operator_create_ceremony_dir"]
    | `Operator.Ceremony, `Operator.Ceremony.directoryNamespace,
        [.standard `all "btc_policy_node_directory_namespace"] => true
    | _, _, _ => false

def underLambdas : Expr → Expr
  | .lam _ _ body _ => underLambdas body
  | e => e

/-- Whether `impl` is the override Lean writes for `n`, the constructor number `T.ctorIdx` of an
inductive type `T` (`Lean/Meta/Constructions/CtorIdx.lean`). Lean writes neither when the name is
taken, so a source can declare the pair itself and the names prove nothing: the bodies are read.
The kernel's body must be `T.casesOn` of the last argument, giving each constructor its own number,
and the compiled one `getObjTagNat` of the last argument, which reads that number from the object.
Both must have as many lambdas as `T` has parameters and indices, and one: with another count "the
last argument" is not the same one in the two bodies.
A type with one constructor gets no override from Lean: its value can be stored as the field
alone, whose tag is another number. -/
def isGeneratedCtorIdx (env : Environment) (n impl : Name) : Bool := Id.run do
  let .str t "ctorIdx" := n | return false
  let some (.inductInfo type) := env.find? t | return false
  let some (.defnInfo proved) := env.find? n | return false
  let some (.defnInfo compiled) := env.find? impl | return false
  let cases := underLambdas proved.value
  let args := cases.getAppArgs
  let major := type.numParams + 1 + type.numIndices
  let numbers := args.extract (major + 1) args.size |>.map underLambdas
  let tag := underLambdas compiled.value
  return impl == .str n "_impl" && env.getModuleIdxFor? t == env.getModuleIdxFor? n
    && type.numCtors != 1
    && cases.getAppFn.isConstOf (.str t "casesOn") && isCasesOnRecursor env (.str t "casesOn")
    && args[major]? == some (.bvar 0)
    && numbers == (Array.range type.numCtors).map mkRawNatLit
    && compiled.type == proved.type
    && proved.value.getNumHeadLambdas == major && compiled.value.getNumHeadLambdas == major
    && tag.isAppOfArity ``getObjTagNat 2 && tag.appArg! == .bvar 0

/-- Whether two terms differ in the proofs inside them alone. Compiled code holds no proof. -/
partial def sameButProofs (a b : Expr) : MetaM Bool := do
  if a == b then return true
  let same ← match a, b with
    | .app f x, .app g y => sameButProofs f g <&&> sameButProofs x y
    | .lam n t x i, .lam _ u y _ => sameButProofs t u <&&>
      (Meta.withLocalDecl n i t fun v => sameButProofs (x.instantiate1 v) (y.instantiate1 v))
    | .forallE n t x i, .forallE _ u y _ => sameButProofs t u <&&>
      (Meta.withLocalDecl n i t fun v => sameButProofs (x.instantiate1 v) (y.instantiate1 v))
    | .letE n t v x _, .letE _ u w y _ => sameButProofs t u <&&> sameButProofs v w <&&>
      (Meta.withLetDecl n t v fun v => sameButProofs (x.instantiate1 v) (y.instantiate1 v))
    | .mdata _ x, y => sameButProofs x y
    | x, .mdata _ y => sameButProofs x y
    | .proj s n x, .proj t m y => pure (s == t && n == m) <&&> sameButProofs x y
    | _, _ => pure false
  pure same <||> (Meta.isProof a <&&> Meta.isProof b)

/-- Whether `n` is the body Lean compiles for a recursive function `f` that it proved to end: the equation
of `f` as written, each recursive call renamed (`Lean/Elab/PreDefinition/Basic.lean`). The compiler
takes `f._unsafe_rec` for any `f` whenever a declaration has that name, so the name proves nothing. -/
def isGeneratedRec (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some f := Compiler.isUnsafeRecName? n | return false
  let some (.defnInfo proved) := env.find? f | return false
  let some (.defnInfo compiled) := env.find? n | return false
  let some (names, body) := ((Elab.Structural.eqnInfoExt.find? env f).map fun e => (e.declNames, e.value)) <|>
    (Elab.WF.eqnInfoExt.find? env f).map fun e => (e.declNames, e.value) | return false
  let called := body.replace fun
    | .const g us => if names.contains g then some (.const (Compiler.mkUnsafeRecName g) us) else none
    | _ => none
  pure (proved.safety == DefinitionSafety.safe && compiled.type == proved.type) <&&>
    sameButProofs compiled.value called

/-- The guard retries its snapshot swap until it publishes the transition. -/
def endless (moduleName name : Name) : Bool :=
  let name := privateToUserName name
  let name := (Compiler.isUnsafeRecName? name).getD name
  moduleName == `Node.Poison && name == `Node.Poison.State.publish

/-- The walked types in the signature of a native function that are not opaque. Lean picks the form of an
inductive type's values from its constructors: one with a single empty constructor is a plain number to
it, and an object that C returns in its place is never released. A name for a built-in type has the form
of that type, a plain number again for a scalar. So a defined type passes only as the type of an opaque
constant. -/
def openHandles (env : Environment) (signature : Expr) : Array Name :=
  signature.getUsedConstants.filter fun name =>
    ((env.getModuleIdxFor? name).any fun i => checkedModule env.header.moduleNames[i.toNat]!) &&
      match env.find? name with
      | some (.inductInfo _) => true
      | some (.defnInfo d) => d.type.getForallBody.isSort && !(d.value.isAppOfArity ``NonemptyType.type 1 &&
        d.value.appArg!.constName?.any fun type => env.find? type matches some (.opaqueInfo _))
      | _ => false

/-- What the kernel does not unfold in `info`, so a program that runs it does what nothing proved. An
opaque type, the handle of a native object, is erased and holds no value, also when it comes with the
proof that it has one. -/
def unfolds? (info : ConstantInfo) : Option String :=
  match info with
  | .opaqueInfo o => if o.type.isSort || o.type.isConstOf ``NonemptyType then none else some "opaque"
  | .defnInfo d => match d.safety with
    | .safe => none
    | .unsafe => some "unsafe"
    | .partial => some "partial"
  | _ => if info.isUnsafe then some "unsafe" else none

private def inspect (alreadyChecked : Array Name) : CommandElabM Nat := do
  let env ← getEnv
  let selected := env.header.moduleNames.map fun name =>
    checkedModule name && !alreadyChecked.contains name
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  -- The overrides accepted below, which are themselves `unsafe`.
  let generated : NameSet := env.constants.fold (init := {}) fun found name _ =>
    match Compiler.implementedByAttr.getParam? env name with
    | some impl => if isGeneratedCtorIdx env name impl then found.insert impl else found
    | none => found
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless selected[idx.toNat]! do continue
    let moduleName := env.header.moduleNames[idx.toNat]!
    count := count + 1
    if info matches .axiomInfo _ then
      logError m!"{name} is a declared axiom"
    let dependencies ← liftCoreM (collectAxioms name)
    for axiomName in dependencies do
      unless allowed.contains axiomName do
        logError m!"{name} depends on {axiomName}"
    let native := (getExternAttrData? env name).map (allowedExtern moduleName name)
    if native == some false then
      logError m!"{name} has an extern attribute"
    if native.isSome then
      for handle in openHandles env info.type do
        logError m!"{name} passes {handle}, which is not opaque, to native code"
    if let some impl := Compiler.implementedByAttr.getParam? env name then
      unless isGeneratedCtorIdx env name impl do
        logError m!"{name} has an implemented_by attribute"
    if (regularInitAttr.getParam? env name).isSome || (builtinInitAttr.getParam? env name).isSome then
      logError m!"{name} has an init attribute"
    if (Compiler.isUnsafeRecName? name).isSome then
      unless ← (pure (endless moduleName name) <||> liftCoreM (isGeneratedRec name).run') do
        logError m!"{name} has the name of a body the compiler takes for another"
    else if let some why := unfolds? info then
      unless generated.contains name || native.isSome || endless moduleName name do
        logError m!"{name} is {why}"
  for index in [:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]!
    if selected[index]! then
      for entry in Compiler.CSimp.ext.ext.getModuleEntries env (show ModuleIdx from index) do
        let theoremName := match entry with
          | .global value | .scoped _ value => value.thmName
        logError m!"{theoremName} has a csimp attribute in {moduleName}"
      IO.println s!"module {moduleName}"
  return count

private def walk : CommandElabM Unit := do
  let count ← inspect #[]
  if count == 0 then
    logError "no declarations inspected"
  IO.println s!"declarations {count}"

private def isTest (name : Name) : Bool :=
  (`Tests).isPrefixOf name || (`Node.TestHook).isPrefixOf name

private def panics (name : Name) : Bool :=
  let name := privateToUserName name
  name == `panic || name == `panicCore || name == `panicWithPos ||
  name == `panicWithPosWithDecl || name == `outOfBounds ||
    match name with
    | .str _ final =>
      ["getElem!", "get!", "head!", "tail!", "back!", "getLast!", "front!"].contains final
    | _ => false

/-- Binary.byte projects getElem? and refuses a missing byte. The generic
    instance also stores the unused panicking method in its dictionary. -/
private def optionalByteAccess (caller dependency : Name) (callers : List Name) : Bool :=
  dependency == `outOfBounds && caller == `instGetElem?OfGetElemOfDecidable &&
    callers[1]? == some `Verifier.Binary.byte

private def nodeCalls (root library : Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut todo : Array (Name × List Name) := #[(`main, [root])]
  for moduleName in env.header.moduleNames do
    if isTest moduleName then
      logError m!"panic-free walk: {root} imports test module {moduleName}"
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if (library).isPrefixOf env.header.moduleNames[index.toNat]! && (info.value? true).isSome then
        todo := todo.push (name, [])
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let some (name, callers) := todo.back? | break
    todo := todo.pop
    let caller := callers.headD root
    if isTest (privateToUserName name) then
      logError m!"panic-free walk: {caller} reaches test declaration {name}"
      continue
    if optionalByteAccess caller name callers then continue
    if panics name then
      logError m!"panic-free walk: {caller} reaches {name} (via {callers.reverse})"
      continue
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    -- Proofs are kernel-checked by the replay and erased from the executable.
    if info matches .thmInfo _ then continue
    if let some body := info.value? true then
      for dependency in body.getUsedConstants do
        todo := todo.push (dependency, name :: callers)
    if let some implementation := Compiler.implementedByAttr.getParam? env name then
      todo := todo.push (implementation, name :: callers)
  IO.println s!"node calls {seen.size}"

/-- The node walk inspects the state machine too, all of which the node links; the first walk reaches only
    what the verifier imports. The operator kit is walked from its own entry point. Its walk inspects the
    kit's modules alone: the node walk has inspected the node modules it links. -/
private unsafe def walkNode (operator : Bool) : CommandElabM Unit := do
  enableInitializersExecution
  let library := if operator then `Operator else `Node
  let libraries := if operator then #[library] else #[library, `S25Core]
  let roots := if operator then #[{ module := `Operator.Main : Import }]
    else #[{ module := `Node.Main }, { module := `Node.S25Agreement }]
  let nodeEnv ← importModules roots {} (loadExts := true)
  withEnv nodeEnv do
    nodeCalls (if operator then `Operator.Main else `Node.Main) library
    let otherModules := nodeEnv.header.moduleNames.filter fun name => !libraries.any (·.isPrefixOf name)
    let count ← inspect otherModules
    if count == 0 then
      logError "no node declarations inspected"
    IO.println s!"declarations {count}"

run_cmd do
  match ← IO.getEnv "BTC_POLICY_WALK_ROOT" with
  | some "node" => walkNode false
  | some "operator" => walkNode true
  | _ => walk
