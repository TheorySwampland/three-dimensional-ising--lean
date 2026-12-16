module

public import UniqueCFT.Analysis.Modular.Projection
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Module

/-! The bounded transform is a positive contraction with neither zero
nor one as an eigenvalue. These facts allow use of the continuous
functional calculus on the closed unit interval, including the case
where the endpoints belong to the continuous spectrum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex ClosedSubmodule
open scoped InnerProductSpace ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem transform_nonneg (S : StandardSubspace E) : 0 ≤ transform S := by
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.isPositive_iff' _).mpr ⟨transform_selfAdjoint S, fun x => ?_⟩)
  apply Complex.nonneg_iff.mpr
  constructor
  · change 0 ≤ ⟪transform S x, x⟫_ℝ
    rw [transform_apply, real_inner_smul_left, inner_add_left, proj_inner, proj_inner]
    positivity
  · have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (transform_selfAdjoint S))
    have he := congrArg Complex.im ((LinearMap.isSymmetric_iff_inner_map_self_real _).mp hs x)
    change (starRingEnd ℂ ⟪transform S x, x⟫_ℂ).im = _ at he
    rw [Complex.conj_im] at he
    change -(⟪transform S x, x⟫_ℂ).im = (⟪transform S x, x⟫_ℂ).im at he
    linarith

theorem transform_one_sub (S : StandardSubspace E) :
    1 - transform S = transform S.symplComp :=
  ContinuousLinearMap.ext fun x => (transform_complement S x).symm

theorem transform_le_one (S : StandardSubspace E) : transform S ≤ 1 := by
  rw [← sub_nonneg, transform_one_sub]
  exact transform_nonneg _

theorem transform_norm_le_one (S : StandardSubspace E) : ‖transform S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [transform_apply, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)), one_mul]
  have h (K : ClosedSubmodule ℝ E) : ‖proj K x‖ ≤ ‖x‖ :=
    Submodule.norm_starProjection_apply_le _ _
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith [h S.toClosedSubmodule, h S.toClosedSubmodule.mulI])

theorem spectrum_transform (S : StandardSubspace E) :
    spectrum ℝ (transform S) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  refine ⟨spectrum_nonneg_of_nonneg (transform_nonneg S) ht, ?_⟩
  exact (le_abs_self _).trans ((Real.norm_eq_abs t).ge.trans
    ((spectrum.norm_le_norm_of_mem ht).trans (transform_norm_le_one S)))

theorem transform_fixed_zero (S : StandardSubspace E) {x : E} (h : transform S x = x) :
    x = 0 := by
  have h₁ : flip S x = 0 := by
    have he : ⟪flip S x, flip S x⟫_ℝ = 0 := by
      rw [flip_symm, flip_flip, h, h, sub_self, inner_zero_right]
    exact inner_self_eq_zero.mp he
  have he : x ∈ S.toClosedSubmodule ⊓ S.toClosedSubmodule.mulI := by
    rw [mem_inf, ← proj_eq_self, ← proj_eq_self]
    constructor
    · calc
        _ = transform S x + flip S x := by rw [transform_apply, flip_apply]; module
        _ = x := by rw [h, h₁, add_zero]
    · calc
        _ = transform S x - flip S x := by rw [transform_apply, flip_apply]; module
        _ = x := by rw [h, h₁, sub_zero]
  rwa [S.IsSeparating, mem_bot] at he

theorem transform_injective (S : StandardSubspace E) : Function.Injective (transform S) := by
  intro x y h
  apply sub_eq_zero.mp
  apply transform_fixed_zero S.symplComp
  rw [transform_complement, map_sub, h, sub_self, sub_zero]

theorem transform_dense (S : StandardSubspace E) : DenseRange (transform S) := by
  change Dense (LinearMap.range (transform S).toLinearMap : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    ContinuousLinearMap.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint,
    (transform_selfAdjoint S).star_eq, LinearMap.ker_eq_bot.mpr (transform_injective S)]
  exact Submodule.bot_orthogonal_eq_top

/-- The vanishing endpoint factor has dense range, a common domain
on which the modular group can be defined by bounded calculus. -/
theorem smoothing_dense (S : StandardSubspace E) :
    DenseRange ((transform S) * (1 - transform S) : E →L[ℂ] E) := by
  rw [transform_one_sub]
  exact (transform_dense S).comp (transform_dense S.symplComp) (transform S).continuous

end UniqueCFT.Modular
end
