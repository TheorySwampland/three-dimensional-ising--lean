import UniqueCFT.Lattice.Report.Lift.Invariant
import UniqueCFT.Lattice.Report.Lift.Amplitude
import UniqueCFT.Lattice.Report.Restart.Contraction
import UniqueCFT.Model.Report.RealKernel
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open UniqueCFT UniqueCFT.Report
open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if (mod.toString.splitOn ".").any (fun s => s == "Challenge" || s == "Reference") then
      throwError "Unexpected reference or challenge import {mod}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``Restart.center_change, ``Restart.eventually_signal,
    ``Restart.Marker.measured_contract, ``Restart.Marker.measured_orbit,
    ``Restart.Marker.forgets, ``Restart.exists_marker, ``Restart.exists_tame_selector,
    ``Restart.Tame.output_square, ``Restart.Tame.reference_letter,
    ``Restart.Tame.reference_square, ``Restart.Marker.contractive,
    ``Lift.tendsto_integral_joint, ``Lift.exists_width, ``Lift.Width.change_limit,
    ``Lift.eventually_interior, ``Lift.Interior.response, ``Lift.Width.paired,
    ``Lift.Sound.of_slot, ``Lift.Sound.contract, ``Lift.Sound.stay,
    ``Lift.Sound.exists_fixed, ``Lift.Sound.fixed_unique, ``Lift.Sound.perturb_realized,
    ``Lift.Direction.amplitude_bound]
  for decl in decls do
    unless (env.find? decl).any (·.isTheorem) do
      throwError "Unexpected declaration {decl}"
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    IO.println s!"OK {decl} {axioms}"
  IO.println s!"Confirmed {env.allImportedModuleNames.size} imports and {decls.size} declarations."

