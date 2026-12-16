import UniqueCFT.Field.Reflection
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT

#print axioms UniqueCFT.radial_strict_or_coulomb

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge module {m}"
    if `UniqueCFT.Lattice |>.isPrefixOf m then
      throwError "Unexpected lattice dependency {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for decl in #[``reflected_points_nonneg, ``radial_rp, ``radial_antitone,
      ``radial_convex, ``radial_tendsto_zero, ``radial_hankel_derivative,
      ``radial_strict_or_coulomb, ``radial_weighted_antitone, ``radial_strictAntiOn] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports."
