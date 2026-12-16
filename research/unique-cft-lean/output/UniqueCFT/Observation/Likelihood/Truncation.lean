module

public import UniqueCFT.Observation.Likelihood.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise truncation of the global log density. The region where
either log is large is controlled by higher log moments instead of
negative moments of the full density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

variable {u v R : ℝ}

private theorem log_lipschitz_of_le (hu : 0 < u) (huv : u ≤ v) (hr : |Real.log u| ≤ R) :
    |Real.log v - Real.log u| ≤ Real.exp R * |v - u| := by
  have hl := log_increment_le_rpow_of_le hu huv zero_lt_one le_rfl
  rw [one_mul, Real.rpow_one, Real.rpow_neg_one, mul_comm] at hl
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have h : -Real.log u ≤ R := (neg_le_abs _).trans hr
  simpa only [Real.exp_neg, Real.exp_log hu] using Real.exp_le_exp.mpr h

theorem log_lipschitz_on_box (hu : 0 < u) (hv : 0 < v)
    (hr : max |Real.log u| |Real.log v| ≤ R) :
    |Real.log v - Real.log u| ≤ Real.exp R * |v - u| := by
  rcases le_total u v with h | h
  · exact log_lipschitz_of_le hu h ((le_max_left _ _).trans hr)
  · rw [abs_sub_comm, abs_sub_comm v u]
    exact log_lipschitz_of_le hv h ((le_max_right _ _).trans hr)

/-- On the tail, two extra powers of the log pay for the factor R². -/
private theorem log_power_tail {a b : ℝ} (m : ℕ) (hR : 0 < R)
    (hr : R ≤ max |a| |b|) :
    R ^ 2 * (|b - a| ^ (m + 1)) ^ 2 ≤
      ((2 : ℝ) ^ (m + 1)) ^ 2 * (|a| ^ ((m + 1) * 2 + 2) + |b| ^ ((m + 1) * 2 + 2)) := by
  let M := max |a| |b|
  have hm : 0 ≤ M := hR.le.trans hr
  have he : |b - a| ≤ 2 * M := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (le_max_right _ _) (le_max_left _ _))
  calc
    _ ≤ M ^ 2 * ((2 * M) ^ (m + 1)) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hR.le hr _) (pow_le_pow_left₀
        (pow_nonneg (abs_nonneg _) _) (pow_le_pow_left₀ (abs_nonneg _) he _) _)
        (sq_nonneg _) (sq_nonneg _)
    _ = ((2 : ℝ) ^ (m + 1)) ^ 2 * M ^ ((m + 1) * 2 + 2) := by
      rw [mul_pow, mul_pow, pow_add M ((m + 1) * 2) 2, pow_mul M]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      unfold M
      rcases le_total |a| |b| with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)

/-- Pointwise cost of truncating on the central log box. -/
def logBoxCost (m : ℕ) (R : ℝ) : ℝ := R * ((2 * R) ^ m * Real.exp R) ^ 2

theorem logBoxCost_nonneg (m : ℕ) (hR : 0 ≤ R) : 0 ≤ logBoxCost m R :=
  mul_nonneg hR (sq_nonneg _)

/-- Transfer a log power to an arbitrary input weight. Only the second
moment of that weight, the log moments of order 2(m+1)+2 and the density
difference in L² are needed. -/
theorem weighted_log_power_le (m : ℕ) (hu : 0 < u) (hv : 0 < v) (g : ℝ) (hR : 0 < R) :
    g * |Real.log v - Real.log u| ^ (m + 1) ≤
      R⁻¹ * (g ^ 2 + ((2 : ℝ) ^ (m + 1)) ^ 2 *
        (|Real.log u| ^ ((m + 1) * 2 + 2) + |Real.log v| ^ ((m + 1) * 2 + 2))) +
        logBoxCost m R * (v - u) ^ 2 := by
  let d := |Real.log v - Real.log u|
  have hy : R * (g * d ^ (m + 1)) ≤ g ^ 2 + R ^ 2 * (d ^ (m + 1)) ^ 2 := by
    nlinarith [sq_nonneg (g - R * d ^ (m + 1)), sq_nonneg g, sq_nonneg (R * d ^ (m + 1))]
  rw [← mul_le_mul_iff_right₀ hR, mul_add, ← mul_assoc R R⁻¹, mul_inv_cancel₀ hR.ne', one_mul]
  refine hy.trans ?_
  rcases le_total (max |Real.log u| |Real.log v|) R with hr | hr
  · have he : d ≤ 2 * R := by
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add
        ((le_max_right _ _).trans hr) ((le_max_left _ _).trans hr))
    have hs : d ^ (m + 1) ≤ (2 * R) ^ m * Real.exp R * |v - u| := by
      rw [pow_succ, mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he _) (log_lipschitz_on_box hu hv hr)
        (abs_nonneg _) (by positivity)
    refine add_le_add (le_add_of_nonneg_right (by positivity)) ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) hs 2)
      (sq_nonneg R)).trans_eq ?_
    rw [mul_pow, sq_abs, logBoxCost]
    ring
  · exact (add_le_add_right (log_power_tail m hR hr) (g ^ 2)).trans
      (le_add_of_nonneg_right (mul_nonneg hR.le
        (mul_nonneg (logBoxCost_nonneg m hR.le) (sq_nonneg _))))

end UniqueCFT.Observation
end
