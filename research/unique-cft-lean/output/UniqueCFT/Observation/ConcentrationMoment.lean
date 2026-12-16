module

public import UniqueCFT.Observation.ConcentrationSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Extracting polynomial moments from a square exponential bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.SquareExpBound

open MeasureTheory Real Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : X → ℝ} {a K : ℝ}

/-- Fourth-moment estimate for a local posterior mean. Measurability of its
even powers already follows from the square exponential estimate. -/
theorem fourth (h : SquareExpBound μ m a K) (ha : 0 < a) :
    Integrable (fun x => m x ^ 4) μ ∧ (∫ x, m x ^ 4 ∂μ) ≤ 4 * K / a ^ 2 := by
  have hm : AEMeasurable (fun x => m x ^ 4) μ := by
    have he : (fun x => m x ^ 4) =
        (fun x => (log (exp (a * m x ^ 2)) / a) ^ 2) := by
      funext x
      rw [log_exp, mul_div_cancel_left₀ _ ha.ne', ← pow_mul]
    rw [he]
    exact (h.integrable.aemeasurable.log.div_const _).pow_const _
  have hle (x : X) : m x ^ 4 ≤ 4 * exp (a * m x ^ 2) / a ^ 2 := by
    have hn : 0 ≤ a * m x ^ 2 / 2 := by positivity
    have hx := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (a * m x ^ 2 / 2))
    have hh := pow_le_pow_left₀ hn hx 2
    rw [sq (exp _), ← Real.exp_add, add_halves] at hh
    rw [le_div_iff₀ (by positivity)]
    linear_combination 4 * hh
  have hI := (h.integrable.const_mul 4).div_const (a ^ 2)
  have hi := hI.mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun x => show 0 ≤ m x ^ 4 by positivity)
    (Eventually.of_forall hle)
  refine ⟨hi, (integral_mono hi hI hle).trans ?_⟩
  rw [integral_div, integral_const_mul]
  gcongr
  exact h.integral_le

end UniqueCFT.Observation.SquareExpBound
end
