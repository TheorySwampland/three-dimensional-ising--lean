import UniqueCFT.Conformal.Radial.CubicScalar
import UniqueCFT.Conformal.Radial.Vacuum
import UniqueCFT.Model.Report.Null.Section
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
    ``Radial.Mode.constant,
    ``Radial.transmit_comp,
    ``Radial.fieldAt_scale,
    ``Radial.fieldAt_derivative,
    ``Radial.descendant_mode,
    ``Radial.Primary.pair,
    ``Radial.Primary.place_pair,
    ``Radial.Primary.outer_local,
    ``Radial.Primary.outer_shift,
    ``Radial.factor_action,
    ``Radial.Primary.invert_at,
    ``Radial.primary_two,
    ``Radial.primary_kernel,
    ``Radial.scalar_two,
    ``Radial.Mode.scalar_three,
    ``Radial.cubic_two,
    ``CompactBound.reduced,
    ``Radial.reduced_inverse,
    ``Radial.inverse_essential,
    ``Radial.coordinate_grow,
    ``Radial.coordinate_series,
    ``Radial.shell_partial,
    ``Radial.shell_box,
    ``Radial.series_inverse,
    ``Radial.representative_self,
    ``Radial.representative_other,
    ``Report.Null.invisible_of_coordinates,
    ``Report.Null.coordinates_iff,
    ``Report.Null.radialSection_apply]
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in selected do
    unless (env.find? n).any (·.isTheorem) do throwError "No theorem {n}"
    for ax in (← collectAxioms n) do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {selected.size} theorems across {modules.size} imports."
#print axioms UniqueCFT.Radial.primary_kernel
#print axioms UniqueCFT.Radial.cubic_two
#print axioms UniqueCFT.Report.Null.coordinates_iff
#print axioms UniqueCFT.Report.Null.radialMode
#check UniqueCFT.Report.Null.radialMode
