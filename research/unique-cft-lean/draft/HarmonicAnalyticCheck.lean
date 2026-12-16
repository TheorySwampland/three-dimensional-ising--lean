import UniqueCFT.Analysis.Modular.Analytic.Triple
import UniqueCFT.Analysis.Modular.Analytic.Reflection
import Lean.Elab.Command
import Lean.Util.CollectAxioms

#check UniqueCFT.Modular.AnalyticFamily.strong
#check UniqueCFT.Modular.AnalyticFamily.apply
#check UniqueCFT.Modular.AnalyticFamily.triple
#print axioms UniqueCFT.Modular.AnalyticFamily.triple
#check UniqueCFT.Modular.smoothCore_of_wave
#print axioms UniqueCFT.Modular.smoothCore_of_wave
#check UniqueCFT.Modular.polar_zeroOperator
#print axioms UniqueCFT.Modular.polar_zeroOperator

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected challenge or reference import {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``UniqueCFT.Modular.AnalyticFamily,
    ``UniqueCFT.Modular.AnalyticFamily.apply,
    ``UniqueCFT.Modular.AnalyticFamily.locallyBounded,
    ``UniqueCFT.Modular.AnalyticFamily.strong,
    ``UniqueCFT.Modular.AnalyticFamily.triple,
    ``UniqueCFT.Modular.AnalyticFamily.triple_bound,
    ``UniqueCFT.Modular.AnalyticFamily.triple_periodic,
    ``UniqueCFT.Modular.LocallyBoundedOp,
    ``UniqueCFT.Modular.LocallyBoundedOp.differentiable,
    ``UniqueCFT.Modular.LocallyBoundedOp.differentiable_apply,
    ``UniqueCFT.Modular.LocallyBoundedOp.tendsto_apply,
    ``UniqueCFT.Modular.LocallyBoundedOp.uniform,
    ``UniqueCFT.Modular.cfc_complement_of_reflect,
    ``UniqueCFT.Modular.cfc_injective_of_interior,
    ``UniqueCFT.Modular.cfc_mem_of_reflect,
    ``UniqueCFT.Modular.continuous_zeroWave,
    ``UniqueCFT.Modular.dense_image_of_selfAdjoint,
    ``UniqueCFT.Modular.low_factor,
    ``UniqueCFT.Modular.modulus_injective,
    ``UniqueCFT.Modular.modulus_mul_half,
    ``UniqueCFT.Modular.polar_zeroOperator,
    ``UniqueCFT.Modular.smoothCore_of_dense,
    ``UniqueCFT.Modular.smoothCore_of_selfAdjoint,
    ``UniqueCFT.Modular.smoothCore_of_wave,
    ``UniqueCFT.Modular.wave_half_mul,
    ``UniqueCFT.Modular.zeroOperator,
    ``UniqueCFT.Modular.zeroOperator_injective,
    ``UniqueCFT.Modular.zeroOperator_mem,
    ``UniqueCFT.Modular.zeroOperator_selfAdjoint,
    ``UniqueCFT.Modular.zeroWave,
    ``UniqueCFT.Modular.zeroWave_eq,
    ``UniqueCFT.Modular.zeroWave_pos,
    ``UniqueCFT.Modular.zeroWave_reflect]
  for decl in decls do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Checked {decls.size} declarations and {env.allImportedModuleNames.size} imports."
