module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Changing the two relaxation weights in a projection affects
only its normal residual. The squared increase is quadratic in the
difference of the square roots of the weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Body

open Set Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b D : ℝ} {r s : E}

private theorem residual_ordered (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a ≤ b) (hr : ‖r‖ ≤ D) (s : E) :
    ‖(1-b) • s-(1-a) • r‖^2 ≤ ‖s-r‖^2 + 4*(√b-√a)^2*D^2 := by
  have hd := (norm_nonneg _).trans hr
  have ht := sub_nonneg.mpr hb.2
  have hu := sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
  let z := 2*(√b-√a)*D
  have hz : 0 ≤ z := by unfold z; positivity
  have h₁ : (b-a)*‖r‖ ≤ √b*z := by
    apply (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hab)).trans
    unfold z
    linarith only [mul_nonneg (sq_nonneg (√b-√a)) hd,
      congrArg (fun t => t*D) (sq_sqrt hb.1),congrArg (fun t => t*D) (sq_sqrt ha.1)]
  have h₂ : ‖(1-b) • s-(1-a) • r‖ ≤ (1-b)*‖s-r‖+√b*z := by
    rw [show (1-b) • s-(1-a) • r = (1-b) • (s-r)-(b-a) • r by module]
    apply (norm_sub_le _ _).trans
    rw [norm_smul_of_nonneg ht,norm_smul_of_nonneg (sub_nonneg.mpr hab)]
    exact add_le_add le_rfl h₁
  have h₃ : (1-b)^2 + (√b)^2 ≤ 1 := by
    rw [sq_sqrt hb.1]
    linarith only [mul_nonneg hb.1 ht]
  refine (pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans ?_
  rw [show 4*(√b-√a)^2*D^2 = z^2 by unfold z; ring]
  have hh := mul_le_mul_of_nonneg_right h₃ (add_nonneg (sq_nonneg ‖s-r‖) (sq_nonneg z))
  linarith only [hh,sq_nonneg ((1-b)*z-√b*‖s-r‖)]

theorem residual_square (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : ‖r‖ ≤ D) (hs : ‖s‖ ≤ D) :
    ‖(1-b) • s-(1-a) • r‖^2 ≤ ‖s-r‖^2 + 4*(√b-√a)^2*D^2 := by
  rcases le_total a b with h|h
  · exact residual_ordered ha hb h hr s
  rw [norm_sub_rev,norm_sub_rev s,← neg_sub (√a) (√b),neg_sq]
  exact residual_ordered hb ha h hs r

theorem relaxed_square (B : Body E) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (u v : E)
    (hu : ‖u-B.project u‖ ≤ D) (hv : ‖v-B.project v‖ ≤ D) :
    ‖interpolate b v (B.project v)-interpolate a u (B.project u)‖^2 ≤
      ‖v-u‖^2 + 4*(√b-√a)^2*D^2 := by
  let r := u-B.project u
  let s := v-B.project v
  let z := B.project v-B.project u
  have hr : ⟪z,r⟫ ≤ 0 := by
    rw [real_inner_comm]
    exact B.normal u (B.mem v)
  have hs : 0 ≤ ⟪z,s⟫ := by
    rw [real_inner_comm,show z = -(B.project u-B.project v) by unfold z; module,
      inner_neg_right]
    exact neg_nonneg.mpr (B.normal v (B.mem u))
  have hf : ⟪z,(1-b) • s-(1-a) • r⟫ ≤ ⟪z,s-r⟫ := by
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_nonneg hb.1 hs,mul_nonpos_of_nonneg_of_nonpos ha.1 hr]
  rw [show interpolate b v (B.project v)-interpolate a u (B.project u) =
      z+((1-b) • s-(1-a) • r) by unfold interpolate z r s; module,
    show v-u = z+(s-r) by unfold z r s; module,norm_add_sq_real,norm_add_sq_real]
  have he : ‖(1-b) • s-(1-a) • r‖^2 ≤ ‖s-r‖^2 + 4*(√b-√a)^2*D^2 :=
    residual_square ha hb hu hv
  linarith only [he,hf]

end UniqueCFT.Rigidity.Velocity.Body
end
