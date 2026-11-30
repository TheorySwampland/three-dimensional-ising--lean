module

public import NonzeroQFT.InsertionAnalyticGrowth
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-! # Entire analytic vector series for point insertions

The moment bound (A34) controls the exponential series of a vector together
with all its finite shifts, including the series for its image under the insertion.
-/

public section
noncomputable section

namespace NonzeroQFT

/-- Changing the initial power in an exponential series preserves absolute
convergence at every radius. The binomial coefficient costs at most a doubling
of the radius. -/
private theorem shifted_factorial_series {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hs : ∀ r : ℝ, 0 ≤ r → Summable (fun n : ℕ => r ^ n / n.factorial * u n))
    (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n : ℕ => r ^ n / n.factorial * u (n + m)) := by
  let a := max 1 r
  have ha : 1 ≤ a := le_max_left _ _
  have har : r ≤ a := le_max_right _ _
  have hsum := (summable_nat_add_iff m).2 (hs (2 * a) (by positivity))
  apply (hsum.mul_left (m.factorial : ℝ)).of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hu _))
  intro n
  have hfac : (((n + m).choose m : ℕ) : ℝ) * n.factorial * m.factorial =
      ((n + m).factorial : ℝ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n m
  have hbin : (((n + m).choose m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + m) := by
    exact_mod_cast Nat.choose_le_two_pow (n + m) m
  have hrpow : r ^ n ≤ a ^ (n + m) :=
    (pow_le_pow_left₀ hr har n).trans (pow_le_pow_right₀ ha (Nat.le_add_right n m))
  change _ ≤ (m.factorial : ℝ) * ((2 * a) ^ (n + m) / (n + m).factorial * u (n + m))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hu _)
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), ← hfac, mul_pow]
  calc
    _ = ((n + m).choose m : ℝ) * r ^ n * (m.factorial * n.factorial) := by ring
    _ ≤ (2 : ℝ) ^ (n + m) * a ^ (n + m) * (m.factorial * n.factorial) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hbin hrpow (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

/-- All shifts of the insertion powers have absolutely convergent exponential
series, with the norm taken in the original vector space. -/
theorem insertionAnalytic_shifted_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (v : ℕ → H) {D B : ℝ} {k : ℕ} (hB : 0 ≤ B)
    (h : ∀ n : ℕ, ‖v n‖ ^ 2 ≤ D * (1 + (n : ℝ)) ^ (2 * k) * (B * Real.log (Real.exp 1 + n)) ^ n)
    (m : ℕ) (z : ℂ) : Summable (fun n : ℕ => ‖(z ^ n / (n.factorial : ℂ)) • v (n + m)‖) := by
  simp only [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  exact shifted_factorial_series (fun n => norm_nonneg (v n))
    (insertionAnalytic_summable_scalar hB (fun n => norm_nonneg (v n)) h) m (norm_nonneg z)

/-- Entire analytic-vector summability for all iterates. Taking shift `m + 1` gives
the exponential series of the once-shifted insertion powers. -/
theorem insertionAnalytic_summable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (v : ℕ → H) {D B : ℝ} {k : ℕ} (hB : 0 ≤ B)
    (h : ∀ n : ℕ, ‖v n‖ ^ 2 ≤ D * (1 + (n : ℝ)) ^ (2 * k) * (B * Real.log (Real.exp 1 + n)) ^ n)
    (m : ℕ) (z : ℂ) : Summable (fun n : ℕ => (z ^ n / (n.factorial : ℂ)) • v (n + m)) :=
  (insertionAnalytic_shifted_norm v hB h m z).of_norm

end NonzeroQFT
