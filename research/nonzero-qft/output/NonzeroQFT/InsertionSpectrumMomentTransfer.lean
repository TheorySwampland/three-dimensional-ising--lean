module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Measure.WithDensity

/-! Iteration of the quadratic weight of the insertion spectral measure. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace NonzeroQFT

/-- The mass of the `n`th measure in a quadratic weighting sequence is the `2n`th
absolute moment of the initial measure. -/
theorem insertionSpectrum_moment_transfer (ν : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (ν n)]
    (h : ∀ n, ν (n + 1) = (ν n).withDensity (fun x : ℝ => (‖(x : ℂ)‖₊ : ℝ≥0∞) ^ 2))
    (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ (2 * n)) (ν 0) ∧
      (∫ x : ℝ, |x| ^ (2 * n) ∂(ν 0)) = (ν n).real univ := by
  have hmeas (k : ℕ) : Measurable (fun x : ℝ => ENNReal.ofReal (|x| ^ (2 * k))) := by
    fun_prop
  have hweight (x : ℝ) : (‖(x : ℂ)‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (|x| ^ (2 * 1)) := by
    change ‖(x : ℂ)‖ₑ ^ 2 = _
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, mul_one, ENNReal.ofReal_pow (abs_nonneg x)]
  have heq (k : ℕ) : ν k = (ν 0).withDensity (fun x : ℝ => ENNReal.ofReal (|x| ^ (2 * k))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, ih, show (fun x : ℝ => (‖(x : ℂ)‖₊ : ℝ≥0∞) ^ 2) = _ from funext hweight,
        ← withDensity_mul (ν 0) (hmeas k) (hmeas 1)]
      congr 1
      funext x
      simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg x) _),
        ← pow_add, Nat.mul_succ, mul_one]
  have hmass : (ν n) univ = ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (2 * n)) ∂(ν 0) := by
    rw [heq n, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : 0 ≤ᵐ[ν 0] (fun x : ℝ => |x| ^ (2 * n)) :=
    ae_of_all _ fun x => pow_nonneg (abs_nonneg x) _
  refine ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnonneg).mpr ?_⟩, ?_⟩
  · rw [← hmass]
    exact measure_lt_top (ν n) univ
  · rw [integral_eq_lintegral_of_nonneg_ae hnonneg (by fun_prop), ← hmass]
    rfl

end NonzeroQFT
