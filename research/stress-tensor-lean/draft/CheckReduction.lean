import StressTensor.Construction.Main
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean StressTensor

#check @StressTensor.Construction.realization
#check @StressTensor.Cone.simple
#check @StressTensor.Experiment.Centered.similarity
set_option maxHeartbeats 96000000 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  for name in modules do
    let path := name.toString.splitOn "."
    if path.contains "Reference" || path.contains "Challenge" then
      throwError "Forbidden import {name}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[``StressTensor.Construction.realization, ``StressTensor.Cone.simple,
      ``StressTensor.Experiment.Centered.similarity, ``StressTensor.Construction.Calibration.balance] do
    let some info := env.find? n | throwError "Missing theorem {n}"
    unless info.isTheorem do throwError "Wrong declaration kind"
    let axs ← collectAxioms info.name
    for ax in axs do
      unless allowed.contains ax do throwError "Unexpected axiom {ax}"
    IO.println s!"{n}  {axs}"
  IO.println s!"Imports checked: {modules.size} modules. No challenge or reference imports."
