import UniqueCFT.Model.Report.Spatial.ArcExterior
import UniqueCFT.Model.Report.Spatial.ArcOuter
import UniqueCFT.Model.Report.Spatial.ArcTail
import UniqueCFT.Model.Report.Spatial.ArcSample
import UniqueCFT.Model.Report.Spatial.ArcVector
import UniqueCFT.Model.Report.Spatial.ArcTangent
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
    ``Report.Null.LevelFamily.pair_integral,
    ``Report.Null.LevelFamily.pair_discard,
    ``Report.Radial.CubeChart.arc_outer_bound,
    ``Report.Radial.CubeChart.arc_tail,
    ``Report.Radial.CubeChart.arc_sample,
    ``Report.Radial.CubeChart.arc_sample_limit,
    ``Report.Radial.CubeChart.arc_density_lower,
    ``Report.Radial.CubeChart.arc_density_three,
    ``Report.Radial.CubeChart.arc_tangent_mark,
    ``Report.Radial.CubeChart.arc_pair_fixed,
    ``Report.Radial.CubeChart.arc_full_mark,
    ``Report.Radial.CubeChart.arc_tangent_fixed,
    ``Report.Radial.CubeChart.arc_frame_fixed,
    ``Report.Radial.CubeChart.arc_scalar_frame,
    ``Report.Radial.CubeChart.arc_exterior]
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in selected do
    unless (env.find? n).any (·.isTheorem) do throwError "No theorem {n}"
    for ax in (← collectAxioms n) do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {selected.size} theorems across {modules.size} imports."
#print axioms UniqueCFT.Report.Radial.CubeChart.arc_exterior
