module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! A right difference quotient between two positive exponential
directions recovers a signed test. The bound is independent of the step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter Real
open scoped Topology

def difference (t x y : ℝ) := (exp (t*x) - exp (t*y)) / t

private lemma delta_tendsto (x : ℝ) :
    Tendsto (fun t => (exp (t*x) - 1)/t) (𝓝[>] 0) (𝓝 x) := by
  have hd : HasDerivAt (fun t => exp (t*x)) x 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const x).exp
  simpa only [zero_add, zero_mul, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
    using hd.tendsto_slope_zero_right

lemma difference_tendsto (x y : ℝ) :
    Tendsto (fun t => difference t x y) (𝓝[>] 0) (𝓝 (x-y)) := by
  refine ((delta_tendsto x).sub (delta_tendsto y)).congr fun t => ?_
  rw [← sub_div, sub_sub_sub_cancel_right]
  rfl

private lemma delta_bound {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (x : ℝ) :
    |(exp (t*x) - 1) / t| ≤ exp |x| := by
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, abs_le]
  have hcv := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ 0) ht.le
    (sub_nonneg.mpr hu) (by ring : t + (1-t) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hcv
  have hl : -x ≤ exp |x| :=
    (neg_le_abs x).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have hh := exp_le_exp.mpr (le_abs_self x)
  constructor
  · linarith only [add_one_le_exp (t*x), mul_le_mul_of_nonneg_left hl ht.le]
  linarith only [hcv, ht, mul_le_mul_of_nonneg_left hh ht.le]

lemma difference_bound {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (x y : ℝ) (n : ℕ) :
    |difference t x y ^ n| ≤ 2^n * (exp |x| ^ n + exp |y| ^ n) := by
  have hd : |difference t x y| ≤ exp |x| + exp |y| := by
    have he : difference t x y = (exp (t*x)-1)/t - (exp (t*y)-1)/t := by
      rw [← sub_div, sub_sub_sub_cancel_right]
      rfl
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (delta_bound ht hu _) (delta_bound ht hu _))
  rw [abs_pow]
  rcases le_total (exp |x|) (exp |y|) with h | h
  · refine (pow_le_pow_left₀ (abs_nonneg _) (hd.trans (show _ ≤ 2 * exp |y| by linarith)) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (pow_le_pow_left₀ (abs_nonneg _) (hd.trans (show _ ≤ 2 * exp |x| by linarith)) n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

end UniqueCFT.SignedPivot
end
