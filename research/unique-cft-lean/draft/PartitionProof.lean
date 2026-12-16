import UniqueCFT.Entropy.Planar.Partition.Bisection
import UniqueCFT.Entropy.Planar.Partition.Corner
import UniqueCFT.Entropy.Planar.Partition.Generation
import UniqueCFT.Entropy.Planar.Partition.Span
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge module {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``UniqueCFT.Entropy.Planar.CountableUnits.corner_entry,
    ``UniqueCFT.Entropy.Planar.CountableUnits.corner_lift,
    ``UniqueCFT.Entropy.Planar.CountableUnits.entry_ext,
    ``UniqueCFT.Entropy.Planar.CountableUnits.exists_diagonal,
    ``UniqueCFT.Entropy.Planar.CountableUnits.generated_of_corner,
    ``UniqueCFT.Entropy.Planar.CountableUnits.matrix,
    ``UniqueCFT.Entropy.Planar.CountableUnits.matrix_of_corner,
    ``UniqueCFT.Entropy.Planar.Partition.approximate_self,
    ``UniqueCFT.Entropy.Planar.Partition.bisect,
    ``UniqueCFT.Entropy.Planar.Partition.commute_of_projections,
    ``UniqueCFT.Entropy.Planar.Partition.cut_mem,
    ``UniqueCFT.Entropy.Planar.Partition.cut_negPart,
    ``UniqueCFT.Entropy.Planar.Partition.cut_posPart,
    ``UniqueCFT.Entropy.Planar.Partition.cut_proj,
    ``UniqueCFT.Entropy.Planar.Partition.exists_generators,
    ``UniqueCFT.Entropy.Planar.Partition.mem_closure_span,
    ``UniqueCFT.Entropy.Planar.Partition.self_mem_closure,
    ``UniqueCFT.Entropy.Planar.Partition.sign_mem,
    ``UniqueCFT.Entropy.Planar.Partition.sign_mem_span,
    ``UniqueCFT.Entropy.Planar.Partition.sign_norm,
    ``UniqueCFT.Entropy.Planar.Partition.sign_self,
    ``UniqueCFT.Entropy.Planar.Partition.sign_sq,
    ``UniqueCFT.Entropy.Planar.Partition.strong_sequence]
  for decl in decls do
    let axs ← collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports and {decls.size} declarations."
