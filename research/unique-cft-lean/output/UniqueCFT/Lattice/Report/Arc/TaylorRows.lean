module

public import UniqueCFT.Lattice.Report.Arc.TaylorMap
public import UniqueCFT.Lattice.Report.Null.Extension

/-! The scalar-extended derivative has continuous real rows and
reduces to the ordinary derivative on the residue field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct
open scoped TensorProduct Classical

variable {A E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Base A) (q : A ⊗[ℝ] E) (f : E → E)

theorem taylorMap_rows : ContinuousRows (taylorMap b q f) := by
  intro c l
  simp only [taylorMap,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.baseChange_tmul,
    smul_tmul',smul_eq_mul,map_sum,coefficient_tmul,ContinuousLinearMap.coe_coe]
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun r _ => ?_
  exact continuous_const.smul (ContinuousLinearMap.continuous _)

omit [FiniteDimensional ℝ A] in
theorem residue_smul (c : A) (y : A ⊗[ℝ] E) :
    coefficient b.residue.toLinearMap (c • y) =
      b.residue c • coefficient b.residue.toLinearMap y := by
  induction y using TensorProduct.inductionOn with
  | tmul a y =>
    rw [smul_tmul',smul_eq_mul,coefficient_tmul,coefficient_tmul,
      AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,map_mul,mul_smul]
  | add x y hx hy => rw [smul_add,map_add,map_add,hx,hy,smul_add]

theorem taylorMap_residue (y : A ⊗[ℝ] E) :
    coefficient b.residue.toLinearMap (taylorMap b q f y) =
      fderiv ℝ f (coefficient b.residue.toLinearMap q) (coefficient b.residue.toLinearMap y) := by
  simp only [taylorMap,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,residue_smul,
    coefficient_baseChange,ContinuousLinearMap.coe_coe,map_smul,map_prod,residue_infinitesimal]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Resampling.positive_order b))]
  · simp [iteratedFDeriv_zero_apply]
  intro n _ hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => simp

end UniqueCFT.Report.Arc
end
