import Node.Backend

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
  return ({ post := fun p b l t _ => liftM (post p b l t), now := now.get },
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
      let client : Client := { now := pure 0, post := fun path body _ _ _ => do
        liftM (check (path == "/" && body == expected) "transaction RPC framing")
        seen.set body
        if timeout then throw .timeout
        return ("[" ++ reply "true" ++ "]").toUTF8 }
      if timeout then check (← bad (callTx client ⟨#[1, 171]⟩ preflight .allow) .timeout) "transaction RPC timeout"
      else check ((← ok (callTx client ⟨#[1, 171]⟩ preflight .allow)) matches .bool true) "transaction RPC success"
      let body ← seen.get
      check (body.size == expected.size && body.data.all (· == 0)) "signed transaction RPC retained bytes"

def run : IO UInt32 := do
  transactionBuffers
  let response := fun header => (receive (fun _ => pure (String.toUTF8 header)) 16)
  check (← bad (response "HTTP/1.1 302 Found\r\nLocation: /\r\nContent-Length: 0\r\n\r\n") .redirect) "redirect"
  check (← bad (response "HTTP/1.1 200 OK\r\nContent-Length: 17\r\n\r\n") .oversized) "oversized"
  check (← bad (response "HTTP/1.1 200 OK\r\nContent-Length: 1\r\nContent-Length: 1\r\n\r\nx") .framing) "framing"
  for name in ["Transfer-Encoding", "transfer-encoding"] do
    check (← bad (response s!"HTTP/1.1 200 OK\r\nContent-Length: 1\r\n{name}: identity\r\n\r\nx") .framing) "transfer encoding"
  check (← bad (response "HTTP/1.1 200 OK\r\nContent-Length: 1_0\r\n\r\n") .framing) "grouped length"
  -- One byte at a time, then the end of the stream.
  let closing := fun (served : String) => do
    let sent ← IO.mkRef 0
    receive (toEnd := true) (limit := 16) fun _ => do
      let start ← sent.get
      sent.set (start + 1)
      return served.toUTF8.extract start (start + 1)
  let whole := "HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\nx"
  check ((← ok (closing whole)) == "x".toUTF8 && (← bad (closing (whole ++ "y")) .framing)) "a reply did not end with its stream"
  let spare := "HTTP/1.1 200 OK\r\ncontent-LENGTH: 1\r\n\r\nxyz".toUTF8
  check ((← ok (receive (beyond := true) (limit := 16) fun count => pure (spare.extract 0 count))) == "x".toUTF8 &&
    (← bad (receive (limit := 16) fun count => pure (spare.extract 0 count)) .framing)) "bytes after a complete reply"
  check (!(loopback "127.0.0.1:1_0").isOk) "grouped port"
  check ((loopback "localhost:1000").isOk == false) "ambient address"
  check ((amount (.number "0.000000019")).isOk == false) "fractional satoshi"
  check ((amount (.number "0.00000503")).toOption == some 503) "amount"
  let (c, done) ← fake [("getblockchaininfo","{\"chain\":\"wrong\",\"initialblockdownload\":false}")]
  check (← bad (startup c (some .regtest)) .chain) "chain order"
  done
  let info := ("getblockchaininfo","{\"chain\":\"regtest\",\"initialblockdownload\":false}")
  let idx := ("getindexinfo","{\"txindex\":{\"synced\":true}}")
  let (c, done) ← fake [info,idx,("getnetworkinfo","{\"incrementalfee\":0.00001000}"),("createwallet",error (-32601))]
  check (!(← ok (startup c (some .regtest)))) "wallet warning"
  done
  let (c, _) ← fake [info,("getindexinfo","{}")]
  check (← bad (startup c (some .regtest)) .index) "index"
  let (c, _) ← fake [info,idx,("getnetworkinfo","{\"incrementalfee\":0.00001001}")]
  check (← bad (startup c (some .regtest)) .relay) "relay"
  let (c, _) ← fake [("getblockchaininfo","{\"chain\":\"regtest\",\"initialblockdownload\":true}")]
  check (← bad (startup c (some .regtest)) .downloading) "ibd"
  -- Every call outside the closed set of long operations has the one quick deadline.
  let (c, _) ← fake [tipReply 1 11] 59999
  check ((← ok (tip c)) == ⟨1,11⟩) "quick deadline too early"
  for (method, quick) in [("getblockchaininfo", (discard <| tip ·)), ("createwallet", (createWallet · "w")),
      ("scantxoutset", (discard <| call · "scantxoutset" "\"status\""))] do
    let (c, _) ← fake [(method, "null")] 60000
    check (← bad (quick c) .timeout) s!"{method} outlived the quick deadline"
  let (c, done) ← fake [tipReply 1 11, tipReply 2 12]
  check ((← ok (tip c)) == ⟨1,11⟩ && (← ok (tip c)) == ⟨2,12⟩) "tip observations"
  done
  let (c, done) ← fake [("getblockhash",error (-8)),("getmempoolentry",error (-5)),("getrawtransaction",error (-5)),
    ("getblockchaininfo","[bad"),("gettxout",error (-1)),("gettxout","null")]
  check ((← ok (blockHash c 2)).isNone && (← ok (presence c [0])) == [.absent]) "absent"
  check (← bad (tip c) .malformed) "malformed"
  check (← bad (prevouts c [(0,0)]) (.rpc (-1))) "prevout error"
  check ((← ok (prevouts c [(0,0)])).all Option.isNone) "absent prevout"
  done
  let raw := "0100000001" ++ display 0 ++ "ffffffff00ffffffff0101000000000000000000000000"
  let tx := "{\"txid\":\"" ++ display 1 ++ "\",\"hex\":\"" ++ raw ++ "\"}"
  let (c, _) ← fake [("getrawtransaction",tx)]
  check ((parseRaw ((Verifier.hexDecode raw).getD {})).isOk && (← bad (transaction c 1) .malformed)) "recomputed txid"
  -- A block's reply keeps each transaction's bytes and the first 128 of every deeper string.
  let long := "".pushn 'a' 50000
  let shape := fun (cut : String) => "[{\"result\":{\"tx\":[{\"hex\":\"" ++ long ++ "\",\"vin\":[{\"asm\":\"" ++ cut ++
    "\",\"n\":[\"\",\"b\\\"{" ++ (cut.drop 4).toString ++ "\"]}],\"txid\":\"" ++ long ++ "\"}]}}]"
  let served := s!"HTTP/1.1 200 OK\r\nContent-Length: {(shape long).length}\r\n\r\n{shape long}".toUTF8
  let cutReply := fun (limit : Nat) (cut : Bool) => do
    let sent ← IO.mkRef 0
    receive (cut := cut) (limit := limit) fun count => do
      let start ← sent.get
      sent.set (start + min count 997)
      return served.extract start (start + min count 997)
  check ((← ok (cutReply 101000 true)) == (shape ("".pushn 'a' 128)).toUTF8) "cut block reply"
  check ((← bad (cutReply 101000 false) .oversized) && (← bad (cutReply 100000 true) .oversized)) "block reply bound"
  let whole : Client := { now := pure 0, post := fun _ _ _ _ _ => throw .oversized, postCut := fun _ _ _ _ => throw .stale }
  check (← bad (block whole ⟨1, 11⟩) .stale) "a block reply is read whole"
  let (c, _) ← fake []
  check (← bad (send c {} .allow) .malformed) "local decode"
  IO.println "backend cases passed"
  return 0

end Tests.NodeTest.Backend
