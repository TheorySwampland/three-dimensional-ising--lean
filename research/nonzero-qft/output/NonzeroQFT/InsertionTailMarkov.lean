module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory

namespace NonzeroQFT

/-- A higher absolute moment bounds the second moment outside a positive radius. -/
theorem insertionTail_markov (μ : Measure ℝ) {R : ℝ} (hR : 0 < R) (N : ℕ)
    (hI : Integrable (fun s : ℝ => |s| ^ (2 * (N + 1))) μ) :
    (∫ s in {s : ℝ | R < |s|}, |s| ^ 2 ∂μ) ≤
      (∫ s : ℝ, |s| ^ (2 * (N + 1)) ∂μ) / R ^ (2 * N) := by
  let tail : Set ℝ := {s : ℝ | R < |s|}
  have htail : MeasurableSet tail := measurableSet_lt measurable_const continuous_abs.measurable
  have hpow : 0 < R ^ (2 * N) := pow_pos hR _
  have hscaled := hI.div_const (R ^ (2 * N))
  have hbound : ∀ᵐ s ∂μ.restrict tail, |s| ^ 2 ≤ |s| ^ (2 * (N + 1)) / R ^ (2 * N) := by
    filter_upwards [ae_restrict_mem htail] with s hs
    change R < |s| at hs
    apply (le_div_iff₀ hpow).2
    rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm (|s| ^ (2 * N))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hs.le _) (sq_nonneg _)
  have htailIntegrable : Integrable (fun s : ℝ => |s| ^ 2) (μ.restrict tail) :=
    hscaled.restrict.mono_nonneg (by fun_prop) (ae_of_all _ fun s => sq_nonneg |s|) hbound
  rw [← integral_div]
  exact (integral_mono_ae htailIntegrable hscaled.restrict hbound).trans
    (setIntegral_le_integral hscaled (ae_of_all _ fun s =>
      div_nonneg (pow_nonneg (abs_nonneg s) _) hpow.le))

end NonzeroQFT
