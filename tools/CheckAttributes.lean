import Lean

open Lean Elab

private partial def hasLocalCSimp (stx : Syntax) : Bool :=
  (stx.getKind == ``Parser.Term.attrInstance &&
    stx[0][0][0].getKind == ``Parser.Term.local &&
    stx[1].getKind == ``Parser.Attr.simple &&
    stx[1][0].getId == `csimp) ||
  stx.getArgs.any hasLocalCSimp

private unsafe def checkSource (moduleName path : String) : IO Unit := do
  let input ← IO.FS.readFile path
  let context := Parser.mkInputContext input path
  let options := Elab.async.set {} false
  let (header, parser, messages) ← Parser.parseHeader context
  -- Lean resets this flag after each import. Keep imported modules alive for their initializers.
  enableInitializersExecution
  let (env, messages) ← processHeader header options messages context
    (leakEnv := true) (mainModule := moduleName.toName)
  let state ← Elab.IO.processCommands context parser (Command.mkState env {} options)
  if state.commands.any hasLocalCSimp then
    throw (IO.userError s!"local csimp attribute in {path}")
  let messages := messages ++ state.commandState.messages
  if messages.hasErrors then
    for message in messages.toList do
      if message.severity == .error then
        IO.eprintln (← message.toString)
    throw (IO.userError s!"could not elaborate {path} for the attribute check")

unsafe def main : List String → IO Unit
  | [] => pure ()
  | moduleName :: path :: rest => do
    checkSource moduleName path
    main rest
  | _ => throw (IO.userError "expected a source path after each module name")
