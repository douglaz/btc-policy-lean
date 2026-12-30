import Node.S25.Ingress
import Tests.NodeTest.S25State
import Tests.NodeTest.S25Assembly
import Tests.NodeTest.Tls

namespace Tests.NodeTest.Lifecycle

open Node

private def tell (text : String) : IO Unit := do
  IO.println text
  (← IO.getStdout).flush

private def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do
    tell ("fixture failure: " ++ message)
    throw (IO.userError message)

private def thread (run : Locks.Section → IO α) : IO α := do
  IO.ofExcept (← IO.wait (← Locks.spawn run))

/-- A failure inside a critical section publishes poison and the volatile
    latch, then freezes the deadline heartbeat. A failure outside leaves both clear. -/
private def finishFault (shared : S25State.Shared) (inside : Bool) : IO Unit := do
  let latches ← shared.latches
  check (latches.poisoned == inside && latches.locked == inside)
    (if inside then "critical failure did not set poison and latch" else "outside failure poisoned state")
  thread fun worker => do
    let previous := (← shared.latches).heartbeat
    try shared.deadlineTick worker catch _ => pure ()
    let tick := (← shared.latches).heartbeat
    if inside then
      check (tick == previous) "poison did not freeze the deadline heartbeat"
    else
      check tick.isSome "outside failure stopped the deadline tick"
      let _ ← shared.snapshot worker
  tell "fault verdict passed"

/-- The served fault worker. Its job fails inside the store section, outside every
    section, or only after its response deadline; `shed` holds both permits. `credential`
    authenticates reads on a TLS listener. -/
private def fault (lifecycle : Lifecycle.Loaded) (serve : Server.Handlers → IO Unit) (mode : String)
    (credential : ByteArray := .empty) : IO UInt32 := do
  let shared ← S25State.start (← Tests.NodeTest.S25State.config) (← Clock.system) lifecycle
  let halted := do return (← shared.latches).poisoned
  let _ ← shared.startDeadline (Drivers.waitDeadline shared.clock halted)
  let finish ← IO.Promise.new
  let release ← IO.Promise.new
  let delayed := mode == "late" || mode == "shed"
  if delayed then
    let _ ← IO.asTask (prio := .dedicated) do
      let _ ← (← IO.getStdin).getLine
      release.resolve ()
  let job := fun (owner : S25State.Owner) => do
    if mode == "shed" then
      let _ ← IO.wait release.result?
      return Routes.Reply.error 400 "test job completed"
    if mode == "late" then
      let _ ← IO.wait release.result?
    if mode == "outer" then throw (IO.userError "job failed outside a critical section")
    let _ ← owner.transactIO fun _ _ => throw (IO.userError "store worker failed")
    return Routes.Reply.error 400 "test request"
  let reads ← S25Http.create shared
  let handlers : Server.Handlers := {
    channelBound := 1048576
    sign := fun length read _ => do
      match ← Routes.readSign length read with
      | .error reply => return reply
      -- The verdict waits for the owner's own exit path, after its permit and any poison.
      | .ok body => S25Ingress.respondWithin shared (if delayed then 250 else 5000) job do
          body.wipe
          unless mode == "shed" do finish.resolve ()
    channel := fun _ _ _ _ => pure Channel.failed
    read := fun _ request => reads.respond request
    credential }
  let test ← IO.asTask (prio := .dedicated) do
    let _ ← IO.wait finish.result?
    finishFault shared (mode != "outer")
  tell "ready"
  let _ ← IO.asTask (prio := .dedicated) (serve handlers)
  if mode == "shed" then
    let _ ← IO.wait release.result?
    tell "shed verdict passed"
  else
    IO.ofExcept (← IO.wait test)
  let _ ← (← IO.getStdin).getLine
  return 0

/-- The deadline keeps its second while a refused thread start holds the runtime's task lock. The test
    refuses each thread its later starts for about five seconds, so the drivers that follow the deadline
    thread are late. The time without a tick counts from before the start to the end of the test, so it
    also shows a deadline thread that was held up before its first tick or has not ticked since. The
    PIN slot files are in `dir`. -/
private def refusedStart (dir : System.FilePath) : IO UInt32 := do
  let clock ← Clock.system
  let ticks ← IO.mkRef (0, 0)
  let tick := do
    let now ← IO.monoMsNow
    ticks.modify fun (last, gap) => (now, max gap (now - last))
  let unix := do
    tick
    clock.unix
  let service ← Tests.NodeTest.S25Ingress.fixture dir (source := some { clock with unix })
  let rt ← Tests.NodeTest.S25Assembly.runtime service { now := pure 0, post := fun _ _ _ _ _ => throw .transport }
  let waited ← thread fun _ => do
    let began ← IO.monoMsNow
    ticks.modify fun _ => (began, 0)
    discard <| S25Runtime.start rt ⟨0, 0⟩
    return (← IO.monoMsNow) - began
  check (4000 ≤ waited) "no thread start was refused"
  IO.sleep 1500
  tick
  check ((← ticks.get).2 < 3000) "the deadline stood still"
  tell "deadline kept"
  IO.Process.exit 0

/-- Persistence runs strictly after the volatile latch is visible. -/
private def crash (lifecycle : Lifecycle.Loaded) (after : Bool) : IO UInt32 := do
  let checkpoint ← IO.Promise.new
  let paused ← IO.Promise.new
  let shared ← S25State.create (← Tests.NodeTest.S25State.config) (← Clock.system) do
    let stored ← if after then lifecycle.persistLatch else pure false
    checkpoint.resolve stored
    let _ ← IO.wait paused.result?
    return stored
  let _ ← shared.spawnOwner .sign fun owner =>
    owner.transactIO fun _ _ => throw (IO.userError "fixture fault")
  let stored ← IO.wait checkpoint.result?
  check (stored == after) "latch checkpoint persistence"
  check (← shared.latches).locked "volatile latch was absent during persistence"
  tell "latch checkpoint"
  let _ ← (← IO.getStdin).getLine
  paused.resolve ()
  return 0

/-- With `vectors`, the fault worker serves TLS 1.3 as member 0 of the F74 vector file, at its
    one pinned `endpoint`. It binds that endpoint's host, or `listen` as a node binds
    `listen_addr`. Each of `others` holds the endpoints another member pins, with commas between. -/
def run (path endpoint mode : String) (vectors listen : Option String := none) (others : List String := []) :
    IO UInt32 := do
  let .ok (file, _, _) ← Secret.openConfigFile path false
    | throw (IO.userError "fixture config unavailable")
  let .ok lifecycle ← Lifecycle.load file
    | throw (IO.userError "fixture attributes unavailable")
  tell (if lifecycle.locked then "adopted locked" else "adopted clear")
  match ← lifecycle.checkFresh with
  | .error err =>
    let (status, detail) := err.diagnostic
    IO.eprintln detail
    return status
  | .ok () => pure ()
  if mode == "load" then return 0
  if mode == "refused-start" then return ← refusedStart ((System.FilePath.mk path).parent.getD ".")
  if mode == "before-marker" then
    let _ ← Server.bind endpoint
    tell "bound before claim"
    let _ ← (← IO.getStdin).getLine
    return 0
  if let some file := vectors then
    let (json, tls) ← Tls.identity file
    let some bind := Verifier.SocketAddress.parse (listen.getD endpoint) | throw (IO.userError "fixture endpoint")
    let .ok pins ← Http.arrivalPins [endpoint]
      | IO.eprintln "fixture endpoint does not resolve"; return 130
    let .ok listener ← Server.openTlsListener lifecycle bind.host bind.port.toUInt16 | return 124
    let bearer ← IO.ofExcept (json.getObjValAs? String "bearer")
    let book ← Share.Book.create (others.zipIdx.map fun (endpoints, i) => (i + 1, endpoints.splitOn ","))
    book.lookup
    return ← fault lifecycle (Server.serveTls listener tls pins book) mode ("Bearer " ++ bearer).toUTF8
  let listener ← try some <$> Server.openListener lifecycle endpoint catch _ => pure none
  let some (.ok socket) := listener | return 124
  if mode == "after-marker" then
    tell "ready"
    let _ ← (← IO.getStdin).getLine
    return 0
  if mode == "before-latch" || mode == "after-latch" then
    crash lifecycle (mode == "after-latch")
  else fault lifecycle (Server.serveWith socket) mode

end Tests.NodeTest.Lifecycle
