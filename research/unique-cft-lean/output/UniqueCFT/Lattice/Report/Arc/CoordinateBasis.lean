module

public import UniqueCFT.Lattice.Report.Arc.CoordinateMap
public import UniqueCFT.Analysis.Rigidity.Arc.Coordinate

/-! Identification of tensor columns with the residual and Jacobian
functions of the analytic germ in a fixed real basis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Report.Arc Module
open scoped TensorProduct

variable {A E σ : Type} [CommRing A] [Algebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype σ] [DecidableEq σ] (b : Basis σ ℝ E) (F : E → E)

theorem basisAt_eq (j : σ) : basisAt b.equivFunL j = b j := by
  apply b.equivFunL.injective
  rw [basisAt,ContinuousLinearEquiv.apply_symm_apply]
  ext i
  simp [Basis.equivFunL_apply,Finsupp.single_apply,Pi.single_apply,eq_comm]

omit [DecidableEq σ] in
theorem coordinateFunction_eq (i : σ) :
    coordinateFunction b.equivFunL F i = residual b F i := rfl

theorem coordinateJacobian_eq (i j : σ) :
    coordinateJacobian b.equivFunL F i j = column b F i j := by
  funext x
  rw [coordinateJacobian,basisAt_eq]
  rfl

omit [DecidableEq σ] in
theorem tensor_column (v : σ → A) (l : A →ₗ[ℝ] ℝ) (i : σ) :
    b.repr (Report.Null.coefficient l (∑ j, v j ⊗ₜ[ℝ] b j)) i = l (v i) := by
  simp only [map_sum,Report.Null.coefficient_tmul,map_smul,Basis.repr_self,
    Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  intro j _ hj
  rw [Finsupp.single_eq_of_ne (Ne.symm hj),mul_zero]

end UniqueCFT.Rigidity.Arc
end
