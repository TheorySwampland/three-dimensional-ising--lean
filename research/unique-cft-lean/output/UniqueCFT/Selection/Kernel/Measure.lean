module

public import UniqueCFT.Selection.Loop.Kernel
import UniqueCFT.Selection.PotentialWeight
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The two-sided time probability for weighted convergence. Its integral
formulas apply to arbitrary functions, including extended lower limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set
open scoped ENNReal

/-- The logarithmic time law associated with the smoothing kernel. -/
def timeMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity (fun s => ENNReal.ofReal (timeKernel α s))

namespace timeMeasure

variable {α : ℝ}

theorem absolutelyContinuous (α : ℝ) : timeMeasure α ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem ae_iff (hα : 0 < α) {p : ℝ → Prop} :
    (∀ᵐ s ∂timeMeasure α, p s) ↔ ∀ᵐ s, p s := by
  rw [timeMeasure, ae_withDensity_iff (continuous_timeKernel α).measurable.ennreal_ofReal]
  constructor
  · intro h
    filter_upwards [h] with s hs
    exact hs (ENNReal.ofReal_pos.mpr (timeKernel_pos hα s)).ne'
  · exact fun h => h.mono fun _ hs _ => hs

theorem probability (hα : 0 < α) : IsProbabilityMeasure (timeMeasure α) := by
  constructor
  rw [timeMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (Loop.kernel_integrable hα)
      (.of_forall (timeKernel_nonneg hα)), Loop.kernel_mass hα, ENNReal.ofReal_one]

theorem lintegral (α : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ s, f s ∂timeMeasure α) = ∫⁻ s, ENNReal.ofReal (timeKernel α s) * f s :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable volume
    (continuous_timeKernel α).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) f

theorem integrable_iff (hα : 0 < α) (f : ℝ → ℝ) :
    Integrable f (timeMeasure α) ↔ Integrable (fun s => timeKernel α s * f s) := by
  rw [timeMeasure, integrable_withDensity_iff_integrable_smul₀'
    (continuous_timeKernel α).measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (timeKernel_nonneg hα _), smul_eq_mul]

theorem integral (hα : 0 < α) (f : ℝ → ℝ) :
    (∫ s, f s ∂timeMeasure α) = ∫ s, timeKernel α s * f s := by
  rw [timeMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_timeKernel α).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (timeKernel_nonneg hα _), smul_eq_mul]

theorem smooth (hα : 0 < α) (f : ℝ → ℝ) (t : ℝ) :
    (∫ s, f (t+s) ∂timeMeasure α) = Loop.smooth α f t :=
  integral hα _

end timeMeasure
end UniqueCFT.Selection
end
