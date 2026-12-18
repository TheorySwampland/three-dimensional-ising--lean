import StressTensor.Comparator.Measurement
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

#print axioms tendsto_lattice_stress_coefficient
#check @tendsto_lattice_stress_coefficient

set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  for name in modules do
    let path := name.toString.splitOn "."
    if path.contains "Reference" || path.contains "Challenge" then
      throwError "Forbidden import {name}"
  let some info := env.find? ``tendsto_lattice_stress_coefficient
    | throwError "Missing measurement theorem"
  unless info.isTheorem do throwError "Wrong declaration kind"
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for ax in (← collectAxioms info.name) do
    unless permitted.contains ax do throwError "Unexpected axiom {ax}"
  IO.println s!"Imports checked: {modules.size} modules. No challenge or reference imports."
