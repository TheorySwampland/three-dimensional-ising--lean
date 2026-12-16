import UniqueCFT.Model.DiskLaw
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
    ``Geometry.Sector.reserve_arm,
    ``Geometry.Sector.Wing.exists_slice,
    ``Geometry.Sector.Wing.exists_length,
    ``Geometry.Sector.Wing.Swept.graph,
    ``Geometry.Sector.Wing.Swept.wing_subset,
    ``Geometry.Sector.Wing.inner_shadow,
    ``Geometry.Sector.Wing.outer,
    ``Geometry.Sector.Wing.lower_turn,
    ``Geometry.Sector.Wing.upper_turn,
    ``GNS.arm_approximable,
    ``GNS.completed_openingRate,
    ``GNS.completed_openingTurn,
    ``Modular.Sector.body_converges,
    ``Modular.Sector.converging_ratio,
    ``Modular.Sector.opening_of_arms,
    ``Modular.Sector.diskLaw_of_arms,
    ``Modular.Sector.four,
    ``GNS.completed_diskLaw,
    ``BalancedTangent.diskLaw]
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in selected do
    unless (env.find? n).any (·.isTheorem) do throwError "No theorem {n}"
    for ax in (← collectAxioms n) do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {selected.size} theorems across {modules.size} imports."
#print axioms UniqueCFT.BalancedTangent.diskLaw
#check UniqueCFT.GNS.completed_diskLaw
