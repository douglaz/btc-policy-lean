import Node.Guardian

namespace Node.Main

/-- The modes after `--help`, one usage line each. -/
private def modes : String :=
  "\n       btc-policy-node --ceremony DIR [--allow-weak-kdf] [--allow-durable-config]" ++
  "\n       btc-policy-node --endorse DIR FILE [--pilot-mainnet]" ++
  "\n       btc-policy-node --start DIR FILE [--pilot-mainnet]"

def usage : String := "Usage: btc-policy-node --help" ++ modes

/-- The guardian's own process. Each override for tests is a flag only (`MAN-38`): a variable that
    the process inherits is no explicit choice. -/
private def ceremony (folder : String) (flags : List String) : IO UInt32 := do
  if flags.all fun flag => flag == "--allow-weak-kdf" || flag == "--allow-durable-config" then
    Guardian.ceremony folder Keys.generate (flags.contains "--allow-weak-kdf")
      (flags.contains "--allow-durable-config")
  else
    IO.eprintln usage
    return 2

/-- The mainnet pilot setting is a flag only: it is typed with each endorsement and start. -/
private def pilot : List String → Option Bool
  | [] => some false
  | ["--pilot-mainnet"] => some true
  | _ => none

private def unreadable : IO UInt32 := do
  IO.eprintln Configuration.Error.configRead.diagnostic.2
  return Configuration.Error.configRead.diagnostic.1

def run : List String → IO UInt32
  | ["--help"] => do
    IO.println usage
    pure 0
  | "--ceremony" :: folder :: flags => ceremony folder flags
  | "--endorse" :: folder :: file :: flags => do
    let some pilot := pilot flags | IO.eprintln usage; return 2
    match ← (Verifier.readAtMost file Configuration.maxBytes).toBaseIO with
    | .ok none =>
      IO.eprintln Configuration.Error.oversized.diagnostic.2
      return Configuration.Error.oversized.diagnostic.1
    | .ok (some template) =>
      if let some fault := Configuration.templateFault template then
        IO.eprintln fault.diagnostic.2
        return fault.diagnostic.1
      Guardian.call folder (.endorse pilot template)
    | .error _ => unreadable
  | "--start" :: folder :: file :: flags => do
    let some pilot := pilot flags | IO.eprintln usage; return 2
    -- The start names the configuration by its absolute path, as this process resolves it.
    match ← (IO.FS.realPath file).toBaseIO with
    | .ok resolved => Guardian.call folder (.start pilot resolved.toString)
    | .error _ => unreadable
  | _ => do
    IO.eprintln usage
    pure 2

end Node.Main

def main (args : List String) : IO UInt32 := Node.Main.run args
