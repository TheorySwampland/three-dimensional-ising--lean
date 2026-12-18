module

public import StressTensor.Affine.Translation.Remainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For a shifted signal the loss is quadratic in its increment, with a
cost depending only on the residual in the low-dimensional observation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open UniqueCFT.Observation.Gaussian
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s K : ℝ}

theorem remainder_swap (u v y : E) : remainder u v y = remainder v u y := by
  have he : changeLog u v y = - changeLog v u y := by
    apply Real.exp_injective
    rw [Real.exp_neg]
    apply mul_right_cancel₀ (Real.exp_pos (changeLog v u y)).ne'
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne']
    apply mul_left_cancel₀ (kernel_pos u y).ne'
    rw [← mul_assoc, kernel_change, kernel_change, mul_one]
  rw [remainder, remainder, he, neg_sq, norm_sub_rev]

def energy (s K : ℝ) (u v y : E) : ℝ := (s^2 * ‖v-u‖^2 + ‖y-u‖^2) / K

theorem scaled_log_le (hs : 1 ≤ s) (u v y : E) :
    |s * changeLog u v y| ≤ s^2 * ‖v-u‖^2 + ‖y-u‖^2 := by
  have hp := zero_lt_one.trans_le hs
  have h := abs_real_inner_le_norm (v-u) (y-u)
  rw [abs_mul, abs_of_pos hp, changeLog]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hp.le).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖v-u‖^2 / 2)]
  have hd := mul_le_mul_of_nonneg_right (show s ≤ s^2 by nlinarith) (sq_nonneg ‖v-u‖)
  nlinarith only [hd, sq_nonneg (s * ‖v-u‖ - ‖y-u‖), sq_nonneg ‖y-u‖,
    mul_le_mul_of_nonneg_left h hp.le]

theorem remainder_le (hs : 1 ≤ s) (hk : 1 ≤ K) (u v y : E) :
    remainder u v y ≤ K ^ 2 / s ^ 2 * (1 + energy s K u v y) ^ 2 := by
  have hp := zero_lt_one.trans_le hs
  have hK := zero_lt_one.trans_le hk
  have ha := pow_le_pow_left₀ (abs_nonneg _) (scaled_log_le hs u v y) 2
  rw [sq_abs, mul_pow] at ha
  rw [remainder, energy, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    ← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hK.ne']
  have h := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ s ^ 2 * ‖v-u‖ ^ 2 + ‖y-u‖ ^ 2 by positivity)
  nlinarith only [ha, h, sq_nonneg K, sq_nonneg ‖y-u‖,
    mul_nonneg (sq_nonneg s) (sq_nonneg ‖v-u‖)]

/-- Splitting at H bounds the polynomial cost under an arbitrary change
of law r by exponential moments under the original law. -/
theorem polynomial_cut {x r H : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hH : 1 ≤ H) :
    r * (1 + x)^2 ≤ 4 * H^2 * r +
      128 * Real.exp (-(H/4)) * (r^2 + Real.exp x) := by
  have hp := zero_lt_one.trans_le hH
  rcases le_total x H with hxH|hxH
  · have h : (1+x)^2 ≤ (2*H)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
    exact le_add_of_le_of_nonneg (by nlinarith only [mul_le_mul_of_nonneg_left h hr])
      (by positivity)
  have h : x^2 ≤ 64 * Real.exp (x/4) := by
    have h₁ := pow_le_pow_left₀ (show 0 ≤ x/8 by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (x/8))) 2
    rw [sq (Real.exp _), ← Real.exp_add, show x/8+x/8 = x/4 by ring] at h₁
    linarith only [h₁]
  have h₂ : (1+x)^2 ≤ 256 * Real.exp (-(H/4)) * Real.exp (x/2) := by
    rw [mul_assoc, ← Real.exp_add]
    have he := Real.exp_le_exp.mpr (show x/4 ≤ -(H/4) + x/2 by linarith)
    nlinarith only [h, he, pow_le_pow_left₀ (by positivity : 0 ≤ 1+x)
      (show 1+x ≤ 2*x by linarith) 2]
  have h₃ : 2*r*Real.exp (x/2) ≤ r^2 + Real.exp x := by
    have he : (Real.exp (x/2))^2 = Real.exp x := by rw [sq, ← Real.exp_add, add_halves]
    nlinarith only [he, sq_nonneg (r - Real.exp (x/2))]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact (mul_le_mul_of_nonneg_left h₂ hr).trans
    (by linarith only [mul_le_mul_of_nonneg_left h₃ (Real.exp_pos (-(H/4))).le])

end StressTensor.Affine.Translation
end
