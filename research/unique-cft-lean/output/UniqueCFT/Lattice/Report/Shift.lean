module

public import UniqueCFT.Lattice.Transfer.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dimension-free variation bound for translating a finite Gaussian.
The midpoint density gives the Hellinger affinity directly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory ProbabilityTheory Observation
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem affinity (x z y : E) :
    Real.sqrt (Gaussian.kernel x y) * Real.sqrt (Gaussian.kernel z y) =
      Real.exp (-(‖x - z‖ ^ 2) / 8) * Gaussian.kernel ((2 : ℝ)⁻¹ • (x + z)) y := by
  have hs (r : ℝ) : Real.sqrt (Real.exp r) = Real.exp (r / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le,
      ← Real.exp_add, add_halves]
  rw [Gaussian.kernel, Gaussian.kernel, Gaussian.kernel,
    hs, hs, ← Real.exp_add, ← Real.exp_add,
    real_inner_smul_left, inner_add_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, norm_add_sq_real, norm_sub_sq_real]
  congr 1
  ring

private theorem affinity_bound (a b d : ℝ) :
    8 * d * |a ^ 2 - b ^ 2| ≤
      16 * (a ^ 2 + b ^ 2 - 2 * (a * b)) + (2 * d ^ 2) * (a ^ 2 + b ^ 2) := by
  rcases le_total (a ^ 2) (b ^ 2) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [sq_nonneg (4 * (a - b) + d * (a + b)), sq_nonneg (d * (a - b))]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [sq_nonneg (4 * (a - b) - d * (a + b)), sq_nonneg (d * (a - b))]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The distance uses the full integral of the absolute density difference. -/
theorem shiftDistance_le_norm (x z : E) : Transfer.shiftDistance x z ≤ ‖x - z‖ := by
  by_cases he : x = z
  · simp [he, Transfer.shiftDistance]
  let d := ‖x - z‖
  let c := Real.exp (-(d ^ 2) / 8)
  let m := (2 : ℝ)⁻¹ • (x + z)
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 8) hd)
  have hi := Gaussian.integrable_kernel x
  have hj := Gaussian.integrable_kernel z
  have hk := Gaussian.integrable_kernel m
  have ha : Integrable (fun y => Gaussian.kernel x y + Gaussian.kernel z y) (stdGaussian E) :=
    hi.add hj
  have hb : Integrable (fun y => Gaussian.kernel x y + Gaussian.kernel z y -
      2 * (c * Gaussian.kernel m y)) (stdGaussian E) :=
    ha.sub' ((hk.const_mul _).const_mul _)
  rw [Transfer.shiftDistance, ← integral_const_mul]
  refine (integral_mono ((hi.sub' hj).abs.const_mul _)
    ((hb.const_mul 16).add (ha.const_mul (2 * d ^ 2))) ?_).trans ?_
  · intro y
    have h := affinity_bound (Real.sqrt (Gaussian.kernel x y))
      (Real.sqrt (Gaussian.kernel z y)) d
    rw [Real.sq_sqrt (Gaussian.kernel_pos _ _).le, Real.sq_sqrt (Gaussian.kernel_pos _ _).le,
      affinity] at h
    exact h
  rw [integral_add' (hb.const_mul 16) (ha.const_mul (2 * d ^ 2)),
    integral_const_mul, integral_const_mul, integral_sub ha ((hk.const_mul c).const_mul 2),
    integral_add hi hj, integral_const_mul, integral_const_mul,
    Gaussian.integral_kernel, Gaussian.integral_kernel, Gaussian.integral_kernel]
  change 16 * (1 + 1 - 2 * (c * 1)) + 2 * d ^ 2 * (1 + 1) ≤ 8 * d * d
  unfold c
  linarith only [Real.add_one_le_exp (-(d ^ 2) / 8)]

end UniqueCFT.Report
end
