import UniqueCFT.Limit.TwoMesh.Fixed
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT

#check full_of_two_meshes
#check full_of_incommensurable_meshes
#check two_meshes_iff_unique_full_limit

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge module {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``incommensurable_approx,
    ``geometric_ratio_tendsto,
    ``irrational_log_ratio,
    ``irrational_log_two_div_log_three,
    ``tendsto_inverse_geometric,
    ``geometric_mesh_subseq,
    ``tendsto_of_two_geometric_meshes,
    ``GeometricLimit.subsequential,
    ``geometric_limit_of_full,
    ``full_of_incommensurable_meshes,
    ``full_of_two_meshes,
    ``two_meshes_iff_exists_full,
    ``two_meshes_iff_unique_full_limit,
    ``GeometricLimit.fixed_base,
    ``GeometricLimit.full_of_fixed,
    ``GeometricLimit.full_of_extra_scale,
    ``GeometricLimit.full_of_fixed_three]
  for decl in decls do
    let axs ← collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax}"
    IO.println s!"{decl} {axs}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports and {decls.size} declarations."
