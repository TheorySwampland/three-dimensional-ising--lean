import UniqueCFT.Model.Report.Projection.CenterInjective
import UniqueCFT.Model.Report.Null.DensityLower
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean UniqueCFT in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  for m in modules do
    let path := m.toString.splitOn "."
    if path.contains "Reference" || path.contains "Challenge" then
      throwError "Unexpected import {m}"
  let selected : Array Name := #[
    ``Radial.Primary.outer_shift,
    ``Radial.LocalFunctional.fixed_block,
    ``Report.Null.symmetric_reading,
    ``Report.Projection.symmetric_layers,
    ``Report.Projection.center_translation,
    ``Report.Projection.physical_layer,
    ``Report.Projection.center_observe,
    ``Report.Projection.center_injective,
    ``Report.Null.Marker.projected_shift_constant,
    ``Report.Null.System.noLeading_constant,
    ``Report.Null.mark_generators_level,
    ``Report.Null.lower_noLeading,
    ``Report.Null.lower_shift,
    ``Report.Arc.projected_density,
    ``Report.Null.LevelFamily.transport_value,
    ``Report.Null.lower_fixed_zero,
    ``Report.Null.LevelFamily.density_lower,
    ``Report.Null.LevelFamily.density_three]
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in selected do
    unless (env.find? n).any (·.isTheorem) do throwError "No theorem {n}"
    for ax in (← collectAxioms n) do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {selected.size} theorems across {modules.size} imports."
#print axioms UniqueCFT.Report.Projection.center_injective
#print axioms UniqueCFT.Report.Null.LevelFamily.density_lower
#print axioms UniqueCFT.Report.Null.LevelFamily.density_three
