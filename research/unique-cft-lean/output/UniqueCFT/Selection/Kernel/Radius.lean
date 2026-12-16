module

public import UniqueCFT.Selection.Kernel.Measure
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Null sets in physical radius and in logarithmic time. The Jacobian
never vanishes on the open half-line; no uniform lower bound is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Real

theorem exp_quasiMeasurePreserving :
    QuasiMeasurePreserving exp volume (volume.restrict (Ioi 0)) := by
  refine ⟨continuous_exp.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA hn
  rw [Measure.restrict_apply hA] at hn
  rw [Measure.map_apply continuous_exp.measurable hA]
  have hd : DifferentiableOn ℝ log (A ∩ Ioi 0) :=
    fun x hx => (differentiableAt_log (ne_of_gt hx.2)).differentiableWithinAt
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd hn)
  intro s hs
  exact ⟨exp s, ⟨hs, exp_pos _⟩, log_exp _⟩

theorem log_quasiMeasurePreserving :
    QuasiMeasurePreserving log (volume.restrict (Ioi 0)) volume := by
  refine ⟨measurable_log.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA hn
  rw [Measure.map_apply measurable_log hA, Measure.restrict_apply (measurable_log hA)]
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume differentiable_exp.differentiableOn hn)
  intro r hr
  exact ⟨log r, hr.1, exp_log hr.2⟩

theorem ae_exp_iff {p : ℝ → Prop} :
    (∀ᵐ s, p (exp s)) ↔ ∀ᵐ r ∂volume.restrict (Ioi 0), p r := by
  constructor
  · intro h
    filter_upwards [log_quasiMeasurePreserving.tendsto_ae.eventually h,
      ae_restrict_mem measurableSet_Ioi] with r hr hr'
    rwa [exp_log hr'] at hr
  exact fun h => exp_quasiMeasurePreserving.tendsto_ae.eventually h

theorem timeMeasure.exp_quasiMeasurePreserving (α : ℝ) :
    QuasiMeasurePreserving exp (timeMeasure α) (volume.restrict (Ioi 0)) :=
  ⟨continuous_exp.measurable.aemeasurable,
    ((timeMeasure.absolutelyContinuous α).map continuous_exp.measurable).trans
      Selection.exp_quasiMeasurePreserving.absolutelyContinuous⟩

theorem timeMeasure.ae_exp_iff {α : ℝ} (hα : 0 < α) {p : ℝ → Prop} :
    (∀ᵐ s ∂timeMeasure α, p (exp s)) ↔ ∀ᵐ r ∂volume.restrict (Ioi 0), p r :=
  (timeMeasure.ae_iff hα).trans Selection.ae_exp_iff

end UniqueCFT.Selection
end
