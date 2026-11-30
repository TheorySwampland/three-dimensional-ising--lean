module

public import Mathlib.Probability.Moments.SubGaussian

/-! Factorial growth of moments from a sub-Gaussian moment-generating function. -/

@[expose] public section
namespace ProbabilityTheory.HasSubgaussianMGF

open MeasureTheory
open scoped NNReal

private theorem abs_pow_le_exp_pair (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |x| ^ n ≤ (n.factorial : ℝ) / t ^ n * (Real.exp (t * x) + Real.exp (-t * x)) := by
  have hfactorial : 0 < (n.factorial : ℝ) := by positivity
  have hpow := Real.pow_div_factorial_le_exp (t * |x|) (mul_nonneg ht.le (abs_nonneg x)) n
  rw [mul_pow] at hpow
  have hexp : Real.exp (t * |x|) ≤ Real.exp (t * x) + Real.exp (-t * x) := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  calc
    |x| ^ n ≤ (n.factorial : ℝ) / t ^ n * Real.exp (t * |x|) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (pow_pos ht n)).2
      simpa only [mul_comm] using (div_le_iff₀ hfactorial).1 hpow
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

private theorem factorial_div_sqrt_pow_le_sqrt_factorial (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) / Real.sqrt (n : ℝ) ^ n ≤ Real.sqrt (n.factorial : ℝ) := by
  have ht : 0 < Real.sqrt (n : ℝ) := by positivity
  have hpow : Real.sqrt (n.factorial : ℝ) ≤ Real.sqrt (n : ℝ) ^ n := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (pow_nonneg ht.le n)).1
    rw [Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm n 2, pow_mul,
      Real.sq_sqrt (by positivity)]
    exact_mod_cast n.factorial_le_pow
  apply (div_le_iff₀ (pow_pos ht n)).2
  calc
    (n.factorial : ℝ) = Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) :=
      (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)

/-- A sub-Gaussian MGF bounds the absolute moment of order `n > 0` by a fixed
exponential factor times the square root of `n!`. -/
theorem integral_abs_pow_le_factorial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (n : ℕ) (hn : 0 < n) :
    (∫ ω, |X ω| ^ n ∂μ) ≤ (2 * Real.exp ((c : ℝ) / 2)) ^ n * Real.sqrt (n.factorial : ℝ) := by
  let t := Real.sqrt (n : ℝ)
  let A := (n.factorial : ℝ) / t ^ n
  have ht : 0 < t := by dsimp [t]; positivity
  have hpos := hX.integrable_exp_mul t
  have hneg := hX.integrable_exp_mul (-t)
  have hM : mgf X μ t + mgf X μ (-t) ≤ 2 * Real.exp ((c : ℝ) * (n : ℝ) / 2) := by
    simpa only [two_mul, neg_sq, t, Real.sq_sqrt (Nat.cast_nonneg n)] using
      add_le_add (hX.mgf_le t) (hX.mgf_le (-t))
  calc
    (∫ ω, |X ω| ^ n ∂μ) ≤
        ∫ ω, A * (Real.exp (t * X ω) + Real.exp (-t * X ω)) ∂μ :=
      integral_mono (integrable_pow_abs_of_integrable_exp_mul ht.ne' hpos hneg n)
        ((hpos.add hneg).const_mul A) fun ω => abs_pow_le_exp_pair n ht (X ω)
    _ = A * (mgf X μ t + mgf X μ (-t)) := by
      rw [integral_const_mul, integral_add hpos hneg]
      rfl
    _ ≤ Real.sqrt (n.factorial : ℝ) * (2 * Real.exp ((c : ℝ) * (n : ℝ) / 2)) :=
      mul_le_mul (factorial_div_sqrt_pow_le_sqrt_factorial n hn) hM
        (add_nonneg mgf_nonneg mgf_nonneg) (Real.sqrt_nonneg _)
    _ ≤ (2 * Real.exp ((c : ℝ) / 2)) ^ n * Real.sqrt (n.factorial : ℝ) := by
      rw [mul_comm (Real.sqrt _), mul_pow, show (c : ℝ) * (n : ℝ) / 2 = n * ((c : ℝ) / 2) by ring,
        Real.exp_natCast_mul]
      have htwo : (2 : ℝ) ≤ 2 ^ n := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.one_le_iff_ne_zero.mpr hn.ne')
      gcongr

/-- The same bound applies to the signed moment. -/
theorem integral_pow_le_factorial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (n : ℕ) (hn : 0 < n) :
    (∫ ω, X ω ^ n ∂μ) ≤ (2 * Real.exp ((c : ℝ) / 2)) ^ n * Real.sqrt (n.factorial : ℝ) := by
  calc
    (∫ ω, X ω ^ n ∂μ) ≤ |∫ ω, X ω ^ n ∂μ| := le_abs_self _
    _ ≤ ∫ ω, |X ω| ^ n ∂μ := by
      simpa only [abs_pow] using (abs_integral_le_integral_abs (μ := μ) (f := fun ω => X ω ^ n))
    _ ≤ _ := hX.integral_abs_pow_le_factorial n hn

end ProbabilityTheory.HasSubgaussianMGF
end
