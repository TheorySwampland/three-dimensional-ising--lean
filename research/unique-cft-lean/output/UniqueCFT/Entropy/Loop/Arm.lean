module

public import UniqueCFT.Entropy.Loop.Time
public import UniqueCFT.Entropy.Loop.Nested
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Charging a finite straight-arm comparison to a bounded window of
the logarithmic straight slope. No pointwise bound on that slope is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Real MeasureTheory Set
open scoped Interval

variable {S : Finset Site → ℝ} {b a c L : ℝ}

/-- A logarithmic time window corresponding to the physical radii a to c. -/
def straightWindow (S : Finset Site → ℝ) (a c t : ℝ) : ℝ :=
  ∫ v in (log a)..(log c), straightLog S (t + v)

namespace StripEntropy

/-- The exact logarithmic change of variables on a compact radius
interval. The Jacobian is retained in the finite-arm comparison. -/
theorem window_eq (h : StripEntropy S b) (ha : 0 < a) (hc : a ≤ c) (t : ℝ) :
    IntervalIntegrable (fun r => straightLog S (t + log r) * r⁻¹) volume a c ∧
    (∫ r in a..c, straightLog S (t + log r) * r⁻¹) = straightWindow S a c t := by
  have hf : ContinuousOn log (uIcc a c) := by
    rw [uIcc_of_le hc]
    exact continuousOn_log.mono (fun _ hz => (ha.trans_le hz.1).ne')
  have hm : ∀ r ∈ Ioo (min a c) (max a c), 0 < r := by
    rw [min_eq_left hc]
    exact fun _ hr => ha.trans hr.1
  have hd := fun r hr => hasDerivAt_log (hm r hr).ne'
  have hn := fun r hr => inv_nonneg.mpr (hm r hr).le
  have hi : IntervalIntegrable (fun z => straightLog S (t + z)) volume (log a) (log c) := by
    simpa using (h.integrable_straight (t + log a) (t + log c)).comp_add_left t
  exact ⟨(intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hf hd hn).mpr hi,
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := fun v => straightLog S (t + v)) hf hd hn⟩

/-- One fixed arm of lattice length L exp(t), averaged over physical
radii. Its cost is controlled by an ordinary local integral of Y. -/
theorem arm_bound (h : StripEntropy S b) (ha : 0 < a) (hc : a ≤ c) (t : ℝ) (hl : 0 ≤ L) :
    (∫ r in a..c, excess S (exp t * r) (L * exp t)) ≤ L * straightWindow S a c t := by
  obtain ⟨hg, he⟩ := h.window_eq ha hc t
  rw [← he, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hc (h.integrable_arm ha hc hl t) (hg.const_mul L)
  intro r hr
  have hp := ha.trans_le hr.1
  have hd := (h.straightSweep (mul_pos (exp_pos t) hp)).excess_bounds (L * exp t) (mul_nonneg hl (exp_pos t).le)
  apply hd.2.trans_eq
  change L * exp t * contactRate S (exp t * r) = L * (straightLog S (t + log r) * r⁻¹)
  rw [straightLog, exp_add, exp_log hp]
  field_simp

/-- Bounded radius densities for the straight slope itself cost at
most the density bound times the largest physical radius. -/
theorem window_bound (h : StripEntropy S b) (ha : 0 < a) (hc : a ≤ c) (t : ℝ)
    {χ : ℝ → ℝ} {D : ℝ} (hd : 0 ≤ D) (hχ : ∀ r ∈ Icc a c, χ r ≤ D)
    (hi : IntervalIntegrable (fun r => χ r * straightLog S (t + log r)) volume a c) :
    (∫ r in a..c, χ r * straightLog S (t + log r)) ≤ D * c * straightWindow S a c t := by
  obtain ⟨hg, he⟩ := h.window_eq ha hc t
  rw [← he, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hc hi (hg.const_mul _)
  intro r hr
  have hp := ha.trans_le hr.1
  rw [mul_left_comm (D * c), mul_comm (χ r)]
  apply mul_le_mul_of_nonneg_left _ (h.straight_nonneg _)
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right (hχ r hr) hp.le).trans (mul_le_mul_of_nonneg_left hr.2 hd)

end StripEntropy
end UniqueCFT.Entropy.Sweep
end
