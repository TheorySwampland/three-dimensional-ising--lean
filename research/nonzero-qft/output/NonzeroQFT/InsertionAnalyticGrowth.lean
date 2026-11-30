module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-! Factorial summability from the insertion moment bound (A34). -/

public section

open Filter

namespace NonzeroQFT

/-- The logarithmic moment bound for the squared norms of the insertion powers
gives an absolutely summable exponential series at every nonnegative radius. -/
theorem insertionAnalytic_summable_scalar {u : ℕ → ℝ} {D B : ℝ} {k : ℕ}
    (hB : 0 ≤ B) (hu : ∀ n, 0 ≤ u n)
    (h : ∀ n : ℕ, u n ^ 2 ≤
      D * (1 + (n : ℝ)) ^ (2 * k) * (B * Real.log (Real.exp 1 + n)) ^ n)
    (r : ℝ) (hr : 0 ≤ r) : Summable (fun n : ℕ => r ^ n / n.factorial * u n) := by
  let A := B * (Real.exp 1 + 1)
  let C := Real.sqrt |D| * (2 : ℝ) ^ k
  have hGeom : Summable (fun n : ℕ => (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num [Real.norm_eq_abs])
  refine (hGeom.mul_left C).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * (r * Real.exp 1) ^ 2 * A)]
    with n hn hLarge
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_one
  have hlog_nonneg : 0 ≤ Real.log (Real.exp 1 + n) :=
    Real.log_nonneg (by linarith [Real.exp_pos 1])
  have hlog : Real.log (Real.exp 1 + n) ≤ (Real.exp 1 + 1) * n := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    nlinarith [mul_nonneg (Real.exp_nonneg 1) (sub_nonneg.mpr hn_one)]
  have hbase : 1 + (n : ℝ) ≤ 2 * n := by linarith
  have hu_bound : u n ≤ C * (n : ℝ) ^ k * Real.sqrt (A * n) ^ n := by
    apply (sq_le_sq₀ (hu n) (by positivity)).1
    have hpoly : (C * (n : ℝ) ^ k) ^ 2 = |D| * (2 * (n : ℝ)) ^ (2 * k) := by
      dsimp [C]
      rw [mul_assoc, ← mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), ← pow_mul,
        Nat.mul_comm k 2]
    have hpower : (Real.sqrt (A * n) ^ n) ^ 2 = (A * n) ^ n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
    rw [mul_pow, hpoly, hpower]
    refine (h n).trans ?_
    change D * (1 + (n : ℝ)) ^ (2 * k) * (B * Real.log (Real.exp 1 + n)) ^ n ≤
      |D| * (2 * (n : ℝ)) ^ (2 * k) * (B * (Real.exp 1 + 1) * n) ^ n
    rw [mul_assoc B]
    gcongr
    exact le_abs_self D
  have hFactorial_pos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hFactorial : (n : ℝ) ^ n / n.factorial ≤ Real.exp 1 ^ n := by
    rw [← Real.exp_mul_natCast, one_mul]
    exact Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  have hWeight : r ^ n / n.factorial ≤ (r * Real.exp 1 / (n : ℝ)) ^ n := by
    rw [div_pow, mul_pow]
    apply (div_le_div_iff₀ hFactorial_pos (pow_pos hn_pos _)).2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hFactorial_pos).1 hFactorial) (pow_nonneg hr _)
  have hSmall : (r * Real.exp 1 / (n : ℝ)) * Real.sqrt (A * n) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn_pos).2
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hLarge hn_pos.le]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (div_nonneg (pow_nonneg hr _) hFactorial_pos.le) (hu n))]
  calc
    _ ≤ (r * Real.exp 1 / (n : ℝ)) ^ n * (C * (n : ℝ) ^ k * Real.sqrt (A * n) ^ n) :=
      mul_le_mul hWeight hu_bound (hu n) (by positivity)
    _ = C * ((n : ℝ) ^ k * ((r * Real.exp 1 / (n : ℝ)) * Real.sqrt (A * n)) ^ n) := by
      rw [mul_pow]
      ring
    _ ≤ C * ((n : ℝ) ^ k * (1 / 2) ^ n) := by gcongr

end NonzeroQFT
