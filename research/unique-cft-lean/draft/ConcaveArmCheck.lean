import UniqueCFT.Analysis.ConcaveArm.Thin
import UniqueCFT.Analysis.ConcaveArm.Counterexample
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT.ConcaveArm

#check defect_le_secant
#check defect_le_min
#check thin_quotient_tendsto
#check cappedCubic_counterexample

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge module {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``defect_comm,
    ``UniqueCFT.ConcaveArm.slope_le,
    ``modulus_monotone,
    ``modulus_nonneg,
    ``modulus_tendsto,
    ``defect_eq,
    ``defect_bounds,
    ``defect_le_secant,
    ``defect_le_min,
    ``uniform_defect_le,
    ``defect_isLittleO_min,
    ``thin_bounds,
    ``thin_le_doubled,
    ``thin_quotient_bounds,
    ``thin_quotient_tendsto,
    ``cap_counterexample,
    ``cappedCubic_properties,
    ``cappedCubic_right_derivative,
    ``cappedCubic_counterexample]
  for decl in decls do
    let axs ← collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax}"
    IO.println s!"{decl} {axs}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports and {decls.size} declarations."
