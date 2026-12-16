import UniqueCFT.Model.Loop.PhysicalRoll
import UniqueCFT.Model.Loop.Comparison
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if mod == `Reference || (mod.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference module {mod}"
  let results : Array Name := #[
    ``UniqueCFT.Selection.Loop.FilletBudget.arms,
    ``UniqueCFT.Selection.AngularProbe.Endpoint.local_of_arms,
    ``UniqueCFT.Geometry.Collar.difference_of_rolls,
    ``UniqueCFT.AngularInput.fixed_arms,
    ``UniqueCFT.AngularInput.comparison,
    ``UniqueCFT.FixedArmLimit.short_wings,
    ``UniqueCFT.FixedArmLimit.guard_small,
    ``UniqueCFT.GNS.countable_channel,
    ``UniqueCFT.GNS.countable_exact_scaled,
    ``UniqueCFT.GNS.countable_state,
    ``UniqueCFT.Geometry.Collar.Band.radial_regular,
    ``UniqueCFT.FixedArmLimit.guard_transfer,
    ``UniqueCFT.FixedArmLimit.unit_across,
    ``UniqueCFT.FixedArmLimit.physical_collar,
    ``UniqueCFT.FixedArmLimit.physical_rolls]
  for decl in results do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    IO.println s!"OK {decl} {axioms}"
  IO.println s!"Checked {results.size} declarations, {env.allImportedModuleNames.size} imports."
