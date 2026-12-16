module

public import UniqueCFT.Analysis.Rigidity.Velocity.Force
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The gradient of the length of a flat analytic residual, set to
zero on its zero set, is a uniformly semimonotone vector field.
The estimate uses the Taylor remainder of the residual itself and
does not divide by its length in the error term. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric Filter
open scoped Topology RealInnerProductSpace

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ E]
    {f : E → Y} {x y : E}

def squared (f : E → Y) (x : E) := ‖f x‖^2

def radialTest (f : E → Y) (x : E) :=
  (2*‖f x‖)⁻¹ • gradient (squared f) x

theorem radialTest_apply (hf : DifferentiableAt ℝ f x) (u : E) :
    ⟪radialTest f x,u⟫ = ⟪‖f x‖⁻¹ • f x,fderiv ℝ f x u⟫ := by
  have hh : fderiv ℝ (squared f) x = 2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x) :=
    hf.hasFDerivAt.norm_sq.fderiv
  rw [radialTest,real_inner_smul_left,inner_gradient_left,hh,smul_apply,
    ContinuousLinearMap.comp_apply,real_inner_smul_left,two_smul,mul_inv_rev]
  change ‖f x‖⁻¹*2⁻¹*(⟪f x,fderiv ℝ f x u⟫+⟪f x,fderiv ℝ f x u⟫) = _
  ring

omit [FiniteDimensional ℝ E] in
private theorem unit_le (x y : Y) : ⟪‖x‖⁻¹ • x,y⟫ ≤ ‖y‖ := by
  have hu : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_le_one
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)

theorem radialTest_bound (hf : DifferentiableAt ℝ f x) :
    ‖radialTest f x‖ ≤ ‖fderiv ℝ f x‖ := by
  rcases (norm_nonneg (radialTest f x)).eq_or_lt with h|h
  · rw [← h]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ h
  rw [← sq,← real_inner_self_eq_norm_sq,radialTest_apply hf]
  exact (unit_le _ _).trans ((fderiv ℝ f x).le_opNorm _)

theorem radialTest_support (hf : DifferentiableAt ℝ f x) (y : E) :
    ⟪radialTest f x,y-x⟫ ≤ ‖f y‖-‖f x‖+‖f y-f x-fderiv ℝ f x (y-x)‖ := by
  have he : ⟪‖f x‖⁻¹ • f x,f x⟫ = ‖f x‖ := by
    by_cases hx : f x = 0
    · simp [hx]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]
  have h := unit_le (f x) (-(f y-f x-fderiv ℝ f x (y-x)))
  rw [inner_neg_right,inner_sub_right,inner_sub_right,he,norm_neg] at h
  rw [radialTest_apply hf]
  linarith only [h,unit_le (f x) (f y)]

theorem radialTest_derivative (hf : DifferentiableAt ℝ f x) (u : E) :
    fderiv ℝ (squared f) x u = 2*‖f x‖*⟪radialTest f x,u⟫ := by
  by_cases hx : f x = 0
  · have hh : fderiv ℝ (squared f) x = 2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x) :=
      hf.hasFDerivAt.norm_sq.fderiv
    simp [hh,hx]
  rw [radialTest,real_inner_smul_left,inner_gradient_left,mul_inv_cancel_left₀
    (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hx))]

structure SemiconvexTest (S : Set E) (f : E → Y) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  smooth : ∀ x ∈ S, DifferentiableAt ℝ f x
  size : ∀ x ∈ S, ‖radialTest f x‖ ≤ K*‖x‖
  lower : ∀ x ∈ S, ∀ y ∈ S, -(2*K)*‖y-x‖^2 ≤ ⟪y-x,radialTest f y-radialTest f x⟫

theorem semiconvex_of_taylor {S : Set E} {K : ℝ} (hk : 0 ≤ K)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ K*‖x‖)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ K*‖y-x‖^2) :
    SemiconvexTest S f K := by
  refine ⟨hk,hd,fun x hx => (radialTest_bound (hd x hx)).trans (hb x hx),?_⟩
  intro x hx y hy
  have h₁ := (radialTest_support (hd x hx) y).trans (add_le_add_right (ht x hx y hy) _)
  have h₂ := (radialTest_support (hd y hy) x).trans (add_le_add_right (ht y hy x hx) _)
  rw [← neg_sub y x,inner_neg_right,norm_neg] at h₂
  rw [real_inner_comm,inner_sub_left]
  linarith only [h₁,h₂]

end UniqueCFT.Rigidity.Velocity
end
