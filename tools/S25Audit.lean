import Lean.Elab.Command
import Lean.Util.CollectAxioms
import S25Exhibits
import Node.S25Agreement
import Tests.FedTraceReplay

open Lean

/- Include private proofs and attributed declarations, independently of source formatting. -/
run_cmd do
  let env ← getEnv
  let roots := [`S25Core, `S25Proofs, `S25Exhibits, `Node.S25Agreement, `BtcCodec, `Tests.FedTraceReplay]
  let mut count := 0
  let mut proofs := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless roots.any (·.isPrefixOf mod.module) do continue
    for name in data.constNames do
      count := count + 1
      if let some (.thmInfo _) := env.find? name then proofs := proofs + 1
      for dep in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains dep do
          logError m!"forbidden dependency {dep} in {name}"
  for root in roots do
    unless env.header.moduleNames.contains root do throwError m!"missing audit root {root}"
  IO.println s!"S25 axiom audit: {count} declarations including {proofs} theorem declarations"
