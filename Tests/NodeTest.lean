import Tests.NodeTest.Backend
import Tests.NodeTest.Chain
import Tests.NodeTest.Config
import Tests.NodeTest.Kdf
import Tests.NodeTest.Lifecycle
import Tests.NodeTest.RevisionFive
import Tests.NodeTest.S25State
import Tests.NodeTest.S25Ingress
import Tests.NodeTest.S25Assembly
import Tests.NodeTest.Tls
import Tests.NodeTest.Setup
import Verifier.SHA256

namespace Tests.NodeTest

def run : List String → IO UInt32
  | ["lifecycle", path, endpoint, mode] => Lifecycle.run path endpoint mode
  | ["lifecycle", path, endpoint, mode, vectors] => Lifecycle.run path endpoint mode (some vectors)
  | ["lifecycle", path, endpoint, mode, vectors, listen] => Lifecycle.run path endpoint mode (some vectors) (some listen)
  | "lifecycle" :: path :: endpoint :: mode :: vectors :: listen :: others =>
    Lifecycle.run path endpoint mode (some vectors) (some listen) others
  | ["setup-vectors", directory, bindings] => Setup.vectors directory bindings
  | ["tls-vectors", file] => Tls.vectors file
  | ["tls-dial", file, endpoint] => Tls.dial file endpoint
  | ["tls-names", file, endpoint] => Tls.names file endpoint
  | ["escape-vectors", file] => Tls.escapeVectors file
  | ["revision-five", directory] => RevisionFive.run directory
  | ["s25-state"] => S25State.run
  | ["s25-partials", directory] => S25Ingress.partialTests directory
  | ["s25-partials-heap", directory] => S25Ingress.partialTests directory true
  | ["s25-partial-dispatch", directory, endpoint, mode] => S25Ingress.partialDispatch directory endpoint mode
  | ["s25-partial-schedule", directory, endpoints, mode] => S25Ingress.partialSchedule directory endpoints mode
  | ["s25-link-sever", directory, endpoint, size, hold] => S25Ingress.linkSever directory endpoint size.toNat! (hold == "hold")
  | ["s25-assembly", directory] => S25Assembly.run directory
  | ["s25-assembly", directory, only] => S25Assembly.run directory (some only)
  | ["s25-operator", directory, endpoint, auth, mode] => S25Assembly.operator directory endpoint auth mode
  | ["s25-handoff", directory, endpoint, mode] => S25Assembly.live directory endpoint mode
  | ["s25-ingress", directory] => S25Ingress.run directory
  | ["s25-ingress-heap", directory] => S25Ingress.run directory true
  | ["s25-ingress-listen", directory, endpoint] => S25Ingress.listen directory endpoint
  | ["relay-reply-heap", endpoint] => S25Ingress.replyHeap endpoint
  | ["s25-relay-dispatch", directory, endpoint, mode] => S25Ingress.relayDispatch directory endpoint mode
  | ["backend"] => Backend.run
  | ["chain"] => Chain.run
  | ["config", dir] => Config.run dir
  | ["config-wipes"] => Config.wipes
  | ["wipe-constant"] => Config.wipeConstant
  | ["kdf-vectors", file] => Kdf.vectors file
  | ["key-vector", scalar] => Kdf.keyVector scalar
  | ["key-redraw"] => Kdf.keyRedraw
  | ["scalar-check", hex] => Kdf.scalarCheck hex
  | ["slot-heap"] => Kdf.slotHeap
  | "guardian" :: "0" :: host => Kdf.guardian host
  | "guardian" :: "body-window" :: millis :: host => Kdf.guardian host (bodyMillis := millis.toNat!.toUInt64)
  | "guardian" :: "6" :: quick :: poll :: stall :: retry :: retryMax :: refresh :: host =>
    Kdf.guardian host ⟨quick.toNat!, poll.toNat!, stall.toNat!, retry.toNat!, retryMax.toNat!, refresh.toNat!⟩
  | ["kdf-timing", file] => Kdf.timing file
  | _ => do
    IO.eprintln "Usage: node-test COMMAND ARGS"
    return 2

end Tests.NodeTest

def main (args : List String) : IO UInt32 := do
  try Tests.NodeTest.run args
  catch error =>
    IO.eprintln s!"node-test: {error}"
    pure 1
