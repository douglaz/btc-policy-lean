import Node.Backend
import Node.S25.VaultWallet
import Operator.Vault

namespace Tests.NodeTest.Backend
open Node Node.Http Node.Backend Node.BackendJson Node.Rpc

def check (b : Bool) (label : String) : IO Unit := do
  unless b do throw (IO.userError label)

def ok (action : Call α) : IO α := do
  match ← action.run with
  | .ok x => return x
  | .error e => throw (IO.userError s!"backend {repr e}")

def reply (body : String) (id := 0) : String :=
  "{\"jsonrpc\":\"2.0\",\"id\":" ++ toString id ++ ",\"result\":" ++ body ++ "}"

def fake (rows : List (String × String)) (elapsed := 0) : IO (Client × IO Unit) := do
  let queue ← IO.mkRef rows
  let now ← IO.mkRef 0
  let post : String → ByteArray → Nat → Nat → IO ByteArray := fun (_ : String) (body : ByteArray) (_ _ : Nat) => do
    let (method, result) :: tail ← queue.get | throw (IO.userError "unexpected RPC")
    check ((String.fromUTF8? body).any (fun (s : String) => s.contains method)) ("expected " ++ method)
    queue.set tail
    now.modify (· + elapsed)
    let text := if result.startsWith "[" then result else "[" ++ reply result ++ "]"
    pure text.toUTF8
  return (⟨fun p b l t _ => liftM (post p b l t), now.get⟩,
    do check (← queue.get).isEmpty "unconsumed RPC")

def error (code : Int) := "[{\"jsonrpc\":\"2.0\",\"id\":0,\"error\":{\"code\":" ++ toString code ++ "}}]"

def tipReply (height id : Nat) : String × String :=
  ("getblockchaininfo", "{\"blocks\":" ++ toString height ++ ",\"bestblockhash\":\"" ++ display id ++ "\"}")

def bad (a : Call α) (e : Failure) : IO Bool := do
  match ← a.run with
  | .error x => return x == e
  | _ => return false

private def transactionBuffers : IO Unit := do
  for preflight in [false, true] do
    let method := if preflight then "testmempoolaccept" else "sendrawtransaction"
    let params := if preflight then "[\"01ab\"]" else "\"01ab\""
    let expected := ("[{\"jsonrpc\":\"2.0\",\"id\":0,\"method\":\"" ++ method ++
      "\",\"params\":[" ++ params ++ "]}]").toUTF8
    for timeout in [false, true] do
      let seen ← IO.mkRef ByteArray.empty
      let client : Client := ⟨fun path body _ _ _ => do
        liftM (check (path == "/" && body == expected) "transaction RPC framing")
        seen.set body
        if timeout then throw .timeout
        return ("[" ++ reply "true" ++ "]").toUTF8, pure 0⟩
      if timeout then check (← bad (callTx client ⟨#[1, 171]⟩ preflight .allow) .timeout) "transaction RPC timeout"
      else check ((← ok (callTx client ⟨#[1, 171]⟩ preflight .allow)) matches .bool true) "transaction RPC success"
      let body ← seen.get
      check (body.size == expected.size && body.data.all (· == 0)) "signed transaction RPC retained bytes"

private def walletChecks : IO Unit := do
  let script := ByteArray.mk #[0, 32] ++ ByteArray.mk (Array.replicate 32 1)
  let wallet ← VaultWallet.Handle.create script 0 script []
  let info := ("getwalletinfo", "{\"private_keys_enabled\":false,\"descriptors\":true,\"scanning\":false}")
  let descriptors := fun hash =>
    let marker := VaultWallet.descriptor (VaultWallet.marker wallet.owner 0 hash 1)
    ("listdescriptors", s!"\{\"descriptors\":[\{\"desc\":\"{VaultWallet.descriptor script}\"},\{\"desc\":\"{marker}\"}]}")
  let block := ("getblockhash", s!"\"{display 11}\"")
  let (c, done) ← fake [info, descriptors 11, block, ("listunspent", "[" ++ reply "[]" ++ "]"),
    ("listsinceblock", s!"\{\"lastblock\":\"{display 10}\"}"), tipReply 0 11]
  check (← bad (VaultWallet.read c wallet ⟨0, 11⟩) .internal) "lagging wallet did not allow fallback"
  done
  let checksum := ("getdescriptorinfo", "{\"checksum\":\"fixture\"}")
  let imported := ("importdescriptors", "[" ++ reply "[{\"success\":true}]" ++ "]")
  let (c, done) ← fake [("createwallet", s!"\{\"name\":\"{wallet.name}\"}"), info, descriptors 10, block,
    tipReply 0 11, block,
    ("scantxoutset", s!"\{\"success\":true,\"bestblock\":\"{display 11}\",\"unspents\":[]}"),
    block, block, ("getblockheader", "{\"time\":1}"), block, checksum, imported, block, checksum, imported]
  ok (VaultWallet.build c wallet)
  done

def run : IO UInt32 := do
  transactionBuffers
  walletChecks
  let response := fun header => (receive (fun _ => pure (String.toUTF8 header)) 16)
  check (← bad (response "HTTP/1.1 302 Found\r\nLocation: /\r\nContent-Length: 0\r\n\r\n") .redirect) "redirect"
  check (← bad (response "HTTP/1.1 200 OK\r\nContent-Length: 17\r\n\r\n") .oversized) "oversized"
  check (← bad (response "HTTP/1.1 200 OK\r\nContent-Length: 1\r\nContent-Length: 1\r\n\r\nx") .framing) "framing"
  check (← bad (response "HTTP/1.1 200 OK\r\nContent-Length: 1_0\r\n\r\n") .framing) "grouped length"
  check (!(loopback "127.0.0.1:1_0").isOk) "grouped port"
  check ((loopback "localhost:1000").isOk == false) "ambient address"
  check ((amount (.number "0.000000019")).isOk == false) "fractional satoshi"
  check ((amount (.number "0.00000503")).toOption == some 503) "amount"
  let (c, done) ← fake [("getblockchaininfo","{\"chain\":\"wrong\",\"initialblockdownload\":false}")]
  check (← bad (startup c .regtest) .chain) "chain order"
  done
  let info := ("getblockchaininfo","{\"chain\":\"regtest\",\"initialblockdownload\":false}")
  let idx := ("getindexinfo","{\"txindex\":{\"synced\":true}}")
  let (c, done) ← fake [info,idx,("getnetworkinfo","{\"incrementalfee\":0.00001000}"),("createwallet",error (-32601))]
  check (!(← ok (startup c .regtest))) "wallet warning"
  done
  let (c, _) ← fake [info,("getindexinfo","{}")]
  check (← bad (startup c .regtest) .index) "index"
  let (c, _) ← fake [info,idx,("getnetworkinfo","{\"incrementalfee\":0.00001001}")]
  check (← bad (startup c .regtest) .relay) "relay"
  let (c, _) ← fake [("getblockchaininfo","{\"chain\":\"regtest\",\"initialblockdownload\":true}")]
  check (← bad (startup c .regtest) .downloading) "ibd"
  let (c, _) ← fake [("createwallet","{\"name\":\"w\"}")] 60001
  check (← (createWallet c "w").run <&> Except.isOk) "wallet timeout"
  let (c, _) ← fake [("createwallet","null")] 600000
  check (← bad (createWallet c "w") .timeout) "wallet unbounded"
  let (c, _) ← fake [tipReply 1 11] 60000
  check (← bad (tip c) .timeout) "ordinary timeout"
  let operator (method : String) (elapsed : Nat) : IO Bool := do
    let (c, _) ← fake [(method, "{}")] elapsed
    return (← (Operator.Core.call ⟨c⟩ method).run).isOk
  check (← operator "scantxoutset" 60001) "operator scan refused past the ordinary deadline"
  check (!(← operator "scantxoutset" 600000)) "operator scan unbounded"
  check ((← operator "getblockchaininfo" 59999) && !(← operator "getblockchaininfo" 60000)) "operator read deadline"
  let (c, done) ← fake [tipReply 1 11, tipReply 2 12]
  check ((← ok (tip c)) == ⟨1,11⟩ && (← ok (tip c)) == ⟨2,12⟩) "tip observations"
  done
  let (c, done) ← fake [("getblockhash",error (-8)),("getrawtransaction",error (-5)),
    ("getblockchaininfo","[bad"),("gettxout",error (-1)),("gettxout","null")]
  check ((← ok (blockHash c 2)).isNone && !(← ok (confirmed c 0))) "absent"
  check (← bad (tip c) .malformed) "malformed"
  check (← bad (prevouts c [(0,0)]) (.rpc (-1))) "prevout error"
  check ((← ok (prevouts c [(0,0)])).all Option.isNone) "absent prevout"
  done
  let raw := "0100000001" ++ display 0 ++ "ffffffff00ffffffff0101000000000000000000000000"
  let tx := "{\"txid\":\"" ++ display 1 ++ "\",\"hex\":\"" ++ raw ++ "\"}"
  let (c, _) ← fake [("getrawtransaction",tx)]
  check ((parseRaw ((Verifier.hexDecode raw).getD {})).isOk && (← bad (transaction c 1) .malformed)) "recomputed txid"
  let (c, _) ← fake []
  check (← bad (send c {} .allow) .malformed) "local decode"
  IO.println "backend cases passed"
  return 0

end Tests.NodeTest.Backend
