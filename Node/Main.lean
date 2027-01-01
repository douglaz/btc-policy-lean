import Node.Guardian

namespace Node.Main

def usage : String :=
  "Usage: btc-policy-node --help\n       btc-policy-node --endpoint HOST:PORT [--endpoint HOST:PORT ...] --backend IP:PORT\n" ++
  "       [--listen-addr IP:PORT] [--escape-credential] [--pilot-mainnet] [--allow-weak-kdf]"

def run (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  let some host := Guardian.Host.parse args ⟨[], "", none, false, false, false⟩
    | IO.eprintln usage; return 2
  Guardian.run host

end Node.Main

def main (args : List String) : IO UInt32 := Node.Main.run args
