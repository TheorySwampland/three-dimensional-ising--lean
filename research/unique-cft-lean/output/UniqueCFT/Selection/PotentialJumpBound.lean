module

public import UniqueCFT.Selection.PotentialJumpCost
import Mathlib.Tactic.Linarith

/-! The angular penalty is controlled by the weighted dyadic change
in the raw reading. A direct proof with ordinary Lebesgue integrals
avoids choosing conventions for atoms of a Stieltjes derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Real
open scoped Interval

/-- One constant works for all exponents between zero and one half. -/
def jumpConstant : ℝ := 17 + 2 / Real.log 2

theorem jumpConstant_pos : 0 < jumpConstant :=
  add_pos (by norm_num) (div_pos (by norm_num) (Real.log_pos (by norm_num)))

variable {H : ℝ → ℝ} {p u : ℝ}

/-- Separate the cutoff contribution from the negative power-law part.
The cutoff is supported below three quarters, so halving lands below
three eighths. -/
theorem AngleReading.penalty_point (h : AngleReading H) (hp : 0 < p) (hp' : p < 1)
    (hu : u ∈ Ioc (0 : ℝ) 1) :
    (workDensity p u - powerDensity p u) * H u ≤
      (workDensity p u - powerDensity p u) * H (1 / 4) +
      p * (powerDensity p u * angleLoss H u) +
      workDensity p u * angleJump H u +
      (workDensity p u - (1 - p) * powerDensity p u) * middleGap H := by
  rcases le_or_gt u (3 / 4) with hc | hc
  · have hρ := powerDensity.nonneg hp hu.1.le
    have hV := workDensity.lower hp hp' hu.1.le
    have hgap := h.mono (half_mem hu) (show (3 / 8 : ℝ) ∈ Ioc (0 : ℝ) 1 by norm_num)
      (by linarith only [hc])
    have hhigh : H u - H (1 / 4) ≤ angleJump H u + middleGap H := by
      unfold angleJump middleGap
      linarith only [hgap]
    have hlow : H (1 / 4) - H u ≤ angleLoss H u := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_left hhigh (sub_nonneg.mpr hV),
      mul_le_mul_of_nonneg_left hlow (mul_nonneg hp.le hρ),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hp'.le) hρ) (h.nonneg hu)]
  · rw [workDensity.upper_zero p hc, powerDensity, angleCut.upper hc.le]
    simp

/-- Uniform quantitative transport bound on a single angular line. -/
theorem AngleReading.penalty_bound (h : AngleReading H) (hp : 0 < p) (hp' : p ≤ 1 / 2) :
    (∫ u in (0 : ℝ)..1, (workDensity p u - powerDensity p u) * H u) ≤
      jumpConstant * jumpCost p H := by
  have hi := (powerDensity.angleDensity hp).integrable
  have hj := workDensity.integrable hp
  have hc := (hj.sub hi).mul_const (H (1 / 4))
  have hl := (h.loss_integrable hi).const_mul p
  have hd := h.jump_integrable hj
  have hg := (hj.sub (hi.const_mul (1 - p))).mul_const (middleGap H)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (h.integrable (hj.sub hi)) (((hc.add hl).add hd).add hg)
    (fun _ hu => h.penalty_point hp (by linarith only [hp']) (Ioo_subset_Ioc_self hu))
  rw [intervalIntegral.integral_add ((hc.add hl).add hd) hg,
    intervalIntegral.integral_add (hc.add hl) hd,
    intervalIntegral.integral_add hc hl,
    intervalIntegral.integral_mul_const (H (1 / 4)),
    intervalIntegral.integral_sub hj hi, workDensity.mass hp,
    (powerDensity.angleDensity hp).mass, sub_self, zero_mul, zero_add,
    intervalIntegral.integral_const_mul p, intervalIntegral.integral_mul_const (middleGap H),
    intervalIntegral.integral_sub hj (hi.const_mul (1 - p)),
    intervalIntegral.integral_const_mul (1 - p), workDensity.mass hp,
    (powerDensity.angleDensity hp).mass, mul_one, sub_sub_cancel] at he
  have h₁ := h.loss_bound hp hp'
  have h₂ := h.middle_bound hp hp'
  unfold jumpConstant
  unfold jumpCost lossCost at *
  linarith only [he, h₁, h₂]

end UniqueCFT.Selection
end
