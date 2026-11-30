module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All-order factorial growth from Gaussian bounds on the even moments. -/

public section
namespace NonzeroQFT

open MeasureTheory ProbabilityTheory

/-- Bounding the central binomial coefficient bounds the number of pairings by
two to the power of the number of pairs times its factorial. -/
private theorem wickFactorial_le (n : ℕ) :
    ((2*n).factorial : ℝ) / ((2 : ℝ)^n * n.factorial) ≤ 2^n * n.factorial := by
  apply (div_le_iff₀ (by positivity)).2
  have hfac : Nat.centralBinom n * n.factorial * n.factorial = (2*n).factorial := by
    simpa [Nat.centralBinom_eq_two_mul_choose, two_mul] using
      Nat.add_choose_mul_factorial_mul_factorial n n
  have hi : (Nat.centralBinom n : ℝ) ≤ 4^n := by exact_mod_cast Nat.centralBinom_le_four_pow n
  rw [← hfac]
  push_cast
  have heq : (4 : ℝ)^n = 2^n * 2^n := by rw [← mul_pow]; norm_num
  grw [hi, heq]
  exact le_of_eq (by ring)

/-- The finite positive-source Wick bound at order `2*n` controls the moment of
order `n`, including odd `n`, with only a square root of its factorial. -/
theorem moment_le_sqrt_factorial_of_even {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hX : MemLp (fun ω => X ω ^ n) 2 μ)
    (hvar : (∫ ω, X ω ^ 2 ∂μ) ≤ L^2)
    (heven : (∫ ω, X ω ^ (2*n) ∂μ) ≤
      ((2*n).factorial : ℝ) / ((2 : ℝ)^n * n.factorial) * (∫ ω, X ω ^ 2 ∂μ)^n) :
    (∫ ω, X ω ^ n ∂μ) ≤ (2*L)^n * Real.sqrt (n.factorial : ℝ) := by
  have hsq : (∫ ω, X ω ^ n ∂μ)^2 ≤ ∫ ω, X ω ^ (2*n) ∂μ := by
    have h := variance_nonneg (fun ω => X ω ^ n) μ
    rw [variance_eq_sub hX] at h
    simpa only [mul_comm 2 n, pow_mul, Pi.pow_apply] using sub_nonneg.mp h
  have hn0 : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hprod := mul_le_mul (wickFactorial_le n) (pow_le_pow_left₀ hn0 hvar n)
    (pow_nonneg hn0 _) (show 0 ≤ (2:ℝ)^n * n.factorial by positivity)
  have hs : 2^n * (n.factorial : ℝ) * (L^2)^n ≤ ((2*L)^n * Real.sqrt (n.factorial : ℝ))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have htwo : (2:ℝ)^n ≤ ((2:ℝ)^2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc
      _ ≤ ((2:ℝ)^2)^n * n.factorial * (L^2)^n := by gcongr
      _ = _ := by simp only [mul_pow, ← pow_mul, Nat.mul_comm 2 n]; ring
  exact (le_abs_self _).trans <| (sq_le_sq.mp <| hsq.trans (heven.trans (hprod.trans hs))).trans_eq
    (abs_of_nonneg (by positivity))

end NonzeroQFT
