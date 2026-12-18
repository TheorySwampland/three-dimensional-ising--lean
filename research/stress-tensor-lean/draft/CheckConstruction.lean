import StressTensor.Construction.Calibration
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean StressTensor StressTensor.Construction

#print axioms Construction.transport
#print axioms Construction.calibrate
#print axioms Calibration.complete
#print axioms Probe.exists_probe
#print axioms Native.Shape.window_limit

set_option maxHeartbeats 65000000 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  for name in modules do
    let path := name.toString.splitOn "."
    if path.contains "Reference" || path.contains "Challenge" then
      throwError "Forbidden import {name}"
  for n in #[``Construction.transport, ``Construction.calibrate, ``Calibration.complete,
      ``Probe.exists_probe, ``Native.Shape.window_limit] do
    let some info := env.find? n | throwError "Missing theorem {n}"
    unless info.isTheorem do throwError "Wrong declaration kind"
    let permitted := #[`propext, `Classical.choice, `Quot.sound]
    for ax in (← collectAxioms info.name) do
      unless permitted.contains ax do throwError "Unexpected axiom {ax}"
  IO.println s!"Imports checked: {modules.size} modules. No challenge or reference imports."
