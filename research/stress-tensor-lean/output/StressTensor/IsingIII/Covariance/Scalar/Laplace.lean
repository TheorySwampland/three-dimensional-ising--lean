module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Laplace integrals of the three terms of the subtracted cosine. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Scalar

open MeasureTheory Set Real

variable {s t : ℝ}

/-- The even subtraction makes the integrand nonnegative on both halves. -/
theorem cosine_nonneg (t : ℝ) : 0 ≤ cos t - 1 + t ^ 2 / 2 := by
  linarith only [Real.one_sub_sq_div_two_le_cos (x := t)]

/-- The real part of the complex Laplace integral isolates the cosine. -/
theorem laplace_cosine (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => exp (-s * t) * cos t) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, exp (-s * t) * cos t) = s / (1 + s ^ 2) := by
  let b : ℂ := -(s : ℂ) + Complex.I
  have hb : b.re < 0 := by simp [b, hs]
  have hi := integrableOn_exp_mul_complex_Ioi hb 0
  have he (t : ℝ) : RCLike.re (Complex.exp (b * t)) = exp (-s * t) * cos t := by
    simp [RCLike.re_to_complex, Complex.exp_re, b]
  simp_rw [← he]
  refine ⟨Integrable.re hi, ?_⟩
  rw [integral_re hi, integral_exp_mul_complex_Ioi hb, RCLike.re_to_complex,
    Complex.div_re, Complex.normSq_apply]
  simp [b, sq, add_comm]

/-- The polynomial terms of the subtraction and the Laplace representation
of the fourth inverse power use successive integer Gamma integrals. -/
theorem laplace_square (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ 2 * exp (-s * t)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, t ^ 2 * exp (-s * t)) = 2 / s ^ 3 := by
  constructor
  · simpa only [Real.rpow_one, Real.rpow_two] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 2) one_pos hs
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3) hs
  norm_num [Real.rpow_ofNat, Nat.factorial, ← neg_mul] at he
  rw [he]
  ring

theorem laplace_cube (ht : 0 < t) :
    (∫ s : ℝ in Ioi 0, s ^ 3 * exp (-s * t)) = 6 / t ^ 4 := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 4) ht
  norm_num [Real.rpow_ofNat, Nat.factorial] at he
  simp_rw [neg_mul, mul_comm _ t]
  rw [he]
  ring

/-- A positive kernel on the product of the two open half lines. -/
def weight (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 3 * exp (-p.1 * p.2) * (cos p.2 - 1 + p.2 ^ 2 / 2)

theorem weight_nonneg (hs : 0 < s) (t : ℝ) : 0 ≤ weight (s, t) :=
  mul_nonneg (mul_nonneg (pow_nonneg hs.le _) (exp_pos _).le) (cosine_nonneg t)

theorem weight_row (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => weight (s, t)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, weight (s, t)) = (1 + s ^ 2)⁻¹ := by
  have he (t : ℝ) : weight (s, t) = s ^ 3 * (exp (-s * t) * cos t - exp (-s * t) +
      t ^ 2 * exp (-s * t) / 2) := by
    unfold weight
    ring
  obtain ⟨hc, ec⟩ := laplace_cosine hs
  obtain ⟨hq, eq⟩ := laplace_square hs
  have h₀ := neg_neg_of_pos hs
  have hp := integrableOn_exp_mul_Ioi h₀ 0
  have hu := Integrable.sub' hc hp
  have hv := Integrable.div_const hq 2
  simp_rw [he]
  refine ⟨(hu.add hv).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hu hv, integral_sub hc hp, integral_div, ec, eq,
    integral_exp_mul_Ioi h₀, mul_zero, Real.exp_zero]
  field_simp
  ring

theorem weight_column (ht : 0 < t) :
    (∫ s : ℝ in Ioi 0, weight (s, t)) = 6 * ((cos t - 1 + t ^ 2 / 2) / t ^ 4) := by
  simp only [weight, integral_mul_const, laplace_cube ht]
  ring

end StressTensor.IsingIII.Covariance.Scalar
end
