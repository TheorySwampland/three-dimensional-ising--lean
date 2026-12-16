import UniqueCFT.Conformal.Sector.Transfer.Conclusion
import UniqueCFT.Geometry.Sector.WingSlice
import UniqueCFT.Model.OpeningRate
import UniqueCFT.Model.OpeningTurn
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open UniqueCFT
open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if (mod.toString.splitOn ".").any (fun s => s == "Challenge" || s == "Reference") then
      throwError "Unexpected reference or challenge import {mod}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``Cap.cap_control, ``Cap.cap_period, ``Cap.endpoints,
    ``Entropy.Sector.completed_heights,
    ``Entropy.Pulse.OpeningRate.of_families,
    ``Entropy.Pulse.SharedRows.openingRate,
    ``GNS.completed_constant_tests, ``GNS.completed_openingRate,
    ``GNS.opening_shift, ``GNS.completed_openingTurn,
    ``GNS.completed_disk_tests, ``Geometry.Sector.Wing.exists_slice]
  for decl in decls do
    unless (env.find? decl).any (·.isTheorem) do
      throwError "Unexpected declaration {decl}"
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    IO.println s!"OK {decl} {axioms}"
  IO.println s!"Confirmed {env.allImportedModuleNames.size} imports and {decls.size} declarations."
