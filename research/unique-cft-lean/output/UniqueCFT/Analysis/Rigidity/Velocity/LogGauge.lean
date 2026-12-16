module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! A positive definite analytic quadratic majorant of the squared
norm in every finite-dimensional real normed space. A separate
quadratic form on the weights specifies their compact domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Metric Filter
open scoped Topology Classical

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

def weight (w : ι → ℝ) : ℝ := ∑ i, (w i)^2

theorem weight_nonneg (w : ι → ℝ) : 0 ≤ weight w :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem weight_analytic (w : ι → ℝ) : AnalyticAt ℝ weight w := by
  exact Finset.analyticAt_fun_sum Finset.univ (f := fun i (z : ι → ℝ) => (z i)^2)
    (fun i _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt w).pow 2)

theorem norm_le_weight (w : ι → ℝ) : ‖w‖^2 ≤ weight w := by
  rw [← Real.le_sqrt (norm_nonneg _) (weight_nonneg w)]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) (weight_nonneg w),sq_abs]
  exact Finset.single_le_sum (f := fun j => (w j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

def chart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

def quad (x : E) := ‖(chart E).symm.toContinuousLinearMap‖^2 * weight (chart E x)

theorem quad_analytic (x : E) : AnalyticAt ℝ quad x :=
  analyticAt_const.mul ((weight_analytic _).comp ((chart E).toContinuousLinearMap.analyticAt x))

theorem quad_zero : quad (0:E) = 0 := by simp [quad,weight]

theorem norm_le_quad (x : E) : ‖x‖^2 ≤ quad x := by
  have h := (chart E).symm.toContinuousLinearMap.le_opNorm (chart E x)
  rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at h
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at he
  exact he.trans (mul_le_mul_of_nonneg_left (norm_le_weight _) (sq_nonneg _))

theorem quad_nonneg (x : E) : 0 ≤ quad x := (sq_nonneg _).trans (norm_le_quad x)

omit [FiniteDimensional ℝ E] in
def box (r : ℝ) : Set (E × (ι → ℝ)) :=
  closedBall 0 r ×ˢ {w | weight w ≤ 2}

theorem compact_box (r : ℝ) : IsCompact (box (E := E) (ι := ι) r) := by
  refine (isCompact_closedBall _ _).prod ?_
  have hc : Continuous (weight (ι := ι)) := continuous_iff_continuousAt.mpr fun w =>
    (weight_analytic w).continuousAt
  refine (isCompact_closedBall (0:ι → ℝ) 2).of_isClosed_subset (isClosed_le hc continuous_const) ?_
  intro w hw
  change weight w ≤ 2 at hw
  rw [mem_closedBall,dist_zero_right]
  nlinarith [norm_le_weight w]

end UniqueCFT.Rigidity.Velocity.LogBound
end
