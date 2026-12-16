module

public import UniqueCFT.Lattice.Report.Arc.TaylorTangent
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! A germ preserved by a linear inclusion has the same property
for its derivative at a point over any finite coefficient algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null Filter TensorProduct
open scoped TensorProduct Topology

variable {A E F : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (b : Base A) (z : A ⊗[ℝ] E) (L : E →L[ℝ] F)

private theorem taylorTangent_linear (v : A ⊗[ℝ] E) :
    taylorTangent b z L v = L.toLinearMap.baseChange A v := by
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    rw [tmul_eq_smul_one_tmul,map_smul,map_smul,
      taylorTangent_one b z (L.analyticAt _)]
    simp only [L.fderiv,taylorValue_const,LinearMap.baseChange_tmul,ContinuousLinearMap.coe_coe]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

private theorem taylorMap_include {T : E → E} {U : F → F}
    (hT : AnalyticAt ℝ T (coefficient b.residue.toLinearMap z))
    (hU : AnalyticAt ℝ U (L (coefficient b.residue.toLinearMap z)))
    (he : L ∘ T =ᶠ[𝓝 (coefficient b.residue.toLinearMap z)] U ∘ L)
    (v : A ⊗[ℝ] E) :
    L.toLinearMap.baseChange A (taylorMap b z T v) =
      taylorMap b (L.toLinearMap.baseChange A z) U (L.toLinearMap.baseChange A v) := by
  have hc : taylorTangent b z (L ∘ T) v = taylorTangent b z (U ∘ L) v := by
    rw [taylorTangent,taylorTangent,taylorValue_congr b z (he.fderiv (𝕜 := ℝ))]
  have hl : taylorValue b z L = L.toLinearMap.baseChange A z := by
    simpa only [Function.comp_id,taylorValue_id] using
      taylorValue_linear b z analyticAt_id L
  rw [taylorTangent_comp b z hT (L.analyticAt _),
    taylorTangent_comp b z (L.analyticAt _) hU,taylorTangent_linear,
    taylorTangent_linear,hl,taylorTangent_end,taylorTangent_end] at hc
  exact hc

end UniqueCFT.Report.Arc
end
