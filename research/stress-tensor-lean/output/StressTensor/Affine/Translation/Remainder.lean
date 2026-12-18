module

public import StressTensor.Affine.Translation.Shift

/-! Discrete stationarity cancels the first variation. The remainder
is controlled at both endpoints, so no Taylor expansion on a truncated
prior is necessary. The identity is pointwise in the report. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open UniqueCFT.Observation.Gaussian UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [Fintype Ω]

/-- Log likelihood ratio between signals u and v. -/
def changeLog (u v y : E) : ℝ := ⟪v - u, y - u⟫ - ‖v - u‖ ^ 2 / 2

theorem kernel_change (u v y : E) :
    kernel u y * Real.exp (changeLog u v y) = kernel v y := by
  rw [kernel, kernel, ← Real.exp_add, changeLog,
    inner_sub_right, inner_sub_left, inner_sub_left, norm_sub_sq_real, real_inner_self_eq_norm_sq]
  congr 1
  ring

theorem posterior_change (p : Ω → ℝ) (S T : Ω → E) (y : E)
    (he : density p T y = density p S y) (i : Ω) :
    posterior p S y i * Real.exp (changeLog (S i) (T i) y) = posterior p T y i := by
  rw [posterior, posterior, he, div_mul_eq_mul_div, mul_assoc, kernel_change]

private theorem between {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a * Real.exp w = b) :
    a * w ≤ b - a ∧ b - a ≤ b * w := by
  have l := mul_le_mul_of_nonneg_left (Real.add_one_le_exp w) ha
  have r := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-w)) hb
  rw [he, mul_add, mul_one] at l
  rw [Real.exp_neg, ← he, mul_inv_cancel_right₀ (Real.exp_pos _).ne'] at r
  exact ⟨by linarith, by rw [← he]; linarith only [r]⟩

/-- A two-sided exponential remainder valid even for large log increments. -/
theorem log_remainder {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a * Real.exp w = b) :
    |a * w - (b - a)| ≤ (a + b) * w ^ 2 := by
  obtain ⟨h₁, h₂⟩ := between ha hb he
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  rcases le_total 0 w with h | h
  · have h₃ := mul_le_mul_of_nonneg_right h₂ h
    nlinarith only [h₂, h₃, mul_nonneg ha (sq_nonneg w)]
  · have h₃ := mul_le_mul_of_nonpos_right h₁ h
    nlinarith only [h₂, h₃, mul_nonneg hb (sq_nonneg w)]

/-- Cost of one finite translation, including the quadratic correction
between the log likelihood increment and the infinitesimal score. -/
def remainder (u v y : E) : ℝ := changeLog u v y ^ 2 + ‖v - u‖ ^ 2 / 2

theorem remainder_nonneg (u v y : E) : 0 ≤ remainder u v y := by
  unfold remainder
  positivity

private theorem entry_bound (u v y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a * Real.exp (changeLog u v y) = b) :
    |a * ⟪v-u, y-u⟫ - (b - a)| ≤ (a + b) * remainder u v y := by
  have h := log_remainder ha hb he
  have hs := mul_nonneg ha (sq_nonneg ‖v-u‖)
  have ht := mul_nonneg hb (sq_nonneg ‖v-u‖)
  rw [abs_le, changeLog] at h
  rw [abs_le, remainder]
  unfold changeLog
  constructor <;> linarith only [h.1, h.2, hs, ht]

/-- Pointwise score estimate when the perturbed signal has the same
mixture distribution as the original signal. -/
theorem shifted_score_le (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (S T : Ω → E) (y : E) (he : density p T y = density p S y) :
    |Local.score p S (T - S) y| ≤
      ∑ i, (posterior p S y i + posterior p T y i) * remainder (S i) (T i) y := by
  have hz : ∑ i, (posterior p T y i - posterior p S y i) = 0 := by
    rw [Finset.sum_sub_distrib, sum_posterior p T hp h1, sum_posterior p S hp h1, sub_self]
  rw [← sub_zero (Local.score _ _ _ _), ← hz, Local.score, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
    entry_bound _ _ _ (posterior_nonneg p S hp h1 y i) (posterior_nonneg p T hp h1 y i)
      (posterior_change p S T y he i))

end StressTensor.Affine.Translation
end
