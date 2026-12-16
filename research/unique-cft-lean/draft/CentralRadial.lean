import UniqueCFT.Conformal.Radial.Spectrum
import UniqueCFT.Conformal.Kelvin.Net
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
    ``Kelvin.test_twice,
    ``Kelvin.abs_det_positions,
    ``Kelvin.mixed,
    ``Entropy.Planar.condExp_pull_ae,
    ``Entropy.Planar.reference_map_ae,
    ``Entropy.Planar.AETransport.conjugate_stage,
    ``Kelvin.sample,
    ``Kelvin.germs,
    ``Kelvin.net_of_germs,
    ``Kelvin.net,
    ``Radial.eq_of_plane_free,
    ``Radial.separation,
    ``Radial.fixed,
    ``Radial.S_continuous,
    ``Radial.S_contract,
    ``Radial.S_project,
    ``Radial.S_selfAdjoint,
    ``Radial.S_add,
    ``Radial.S_injective,
    ``Radial.S_positive,
    ``Radial.S_bound,
    ``Radial.S_frame,
    ``Radial.S_compact,
    ``Radial.mode_of_one,
    ``Radial.finite_levels,
    ``Radial.lowModes]
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in selected do
    unless (env.find? n).any (·.isTheorem) do throwError "No theorem {n}"
    for ax in (← collectAxioms n) do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {selected.size} theorems across {modules.size} imports."
#print axioms UniqueCFT.Kelvin.net
#print axioms UniqueCFT.Radial.lowModes
#check UniqueCFT.Radial.lowModes
