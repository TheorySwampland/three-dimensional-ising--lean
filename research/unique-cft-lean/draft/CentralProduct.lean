import UniqueCFT.Conformal.Radial.ProductInversion
import UniqueCFT.Conformal.Radial.ProductContinuous
import UniqueCFT.Conformal.Radial.FixedBlock
import UniqueCFT.Lattice.Report.Null.PowerBound
import UniqueCFT.Model.Report.Null.PhysicalUnit
import UniqueCFT.Model.Report.Null.EnergyMarker
import UniqueCFT.Model.Report.Null.EnergyShift
import UniqueCFT.Model.Report.Projection.CenterLayer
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
    ``Radial.primaryProduct_eq,
    ``Radial.primaryValue_translate,
    ``Radial.primaryValue_scale,
    ``Radial.primaryValue_continuous,
    ``Radial.inverted_pair,
    ``Radial.primaryValue_invert,
    ``Radial.projected_modes,
    ``Radial.LocalFunctional.Averages.average_map,
    ``Scaling.Expansion.constant_zero,
    ``Radial.LocalFunctional.fixed_table,
    ``Radial.LocalFunctional.fixed_block,
    ``Radial.controlled_inverse,
    ``Radial.predict_gauge,
    ``Report.Null.realMode_value,
    ``Report.Null.realMode_inverse_continuous,
    ``Report.Null.posterior_system_energy,
    ``Report.Null.posterior_marker_energy,
    ``Report.Null.System.noLeading,
    ``Report.Null.Marker.projected_shift,
    ``Report.Null.physical_noLeading,
    ``Report.Null.physical_projected_shift_energy,
    ``Report.Arc.Posterior.Solved.reverse_unit,
    ``Report.Null.physical_unit,
    ``Report.Null.power_decay,
    ``Report.Null.power_bound,
    ``Report.Projection.center_descend,
    ``Report.Projection.center_layer,
    ``Report.Projection.center_zero_series]
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in selected do
    unless (env.find? n).any (·.isTheorem) do throwError "No theorem {n}"
    for ax in (← collectAxioms n) do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {selected.size} theorems across {modules.size} imports."
#print axioms UniqueCFT.Radial.primaryValue_invert
#print axioms UniqueCFT.Radial.LocalFunctional.fixed_block
#print axioms UniqueCFT.Report.Null.posterior_marker_energy
#print axioms UniqueCFT.Report.Null.physical_projected_shift_energy
