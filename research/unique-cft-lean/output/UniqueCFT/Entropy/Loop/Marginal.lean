module

public import UniqueCFT.Entropy.Loop.Arm

/-! A bounded marginal on the physical radius is sufficient for the
straight term of the one-sided estimate. No factorization of the test
law is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.StripEntropy

open Real MeasureTheory Set Filter
open scoped Interval

variable {S : Finset Site → ℝ} {a b c : ℝ}

theorem radius_integrable (h : StripEntropy S b) (ha : 0 < a) (hc : a ≤ c) (t : ℝ) :
    IntervalIntegrable (fun r => straightLog S (t + log r)) volume a c := by
  apply IntervalIntegrable.congr _ ((h.window_eq ha hc t).1.continuousOn_mul
    (continuous_id.continuousOn : ContinuousOn (fun r : ℝ => r) (uIcc a c)))
  rw [uIoc_of_le hc]
  intro r hr
  have hp := (ha.trans hr.1).ne'
  dsimp only [id_eq]
  field_simp

theorem radius_bound (h : StripEntropy S b) (ha : 0 < a) (hc : a ≤ c) (t : ℝ) :
    (∫ r in a..c, straightLog S (t + log r)) ≤ c * straightWindow S a c t := by
  have hi : IntervalIntegrable (fun r => 1 * straightLog S (t + log r)) volume a c := by
    simpa using h.radius_integrable ha hc t
  simpa using h.window_bound ha hc t zero_le_one (χ := fun _ => 1) (fun _ _ => le_rfl) hi

/-- Radius averaging of Y at arbitrary physical scale N = exp t. -/
theorem marginal_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : Ω → ℝ}
    {D : ℝ} (h : StripEntropy S b) (ha : 0 < a) (hc : a ≤ c) (t : ℝ)
    (hr : AEMeasurable r μ) (hd : 0 ≤ D)
    (hm : Measure.map r μ ≤ ENNReal.ofReal D • volume.restrict (Ioc a c)) :
    (∫ u, straightLog S (t + log (r u)) ∂μ) ≤ D * c * straightWindow S a c t := by
  let f : ℝ → ℝ := fun x => straightLog S (t + log x)
  have hf : Measurable f := h.measurable_straight.comp (measurable_const.add measurable_log)
  have hi : Integrable f (volume.restrict (Ioc a c)) := (h.radius_integrable ha hc t).1
  have ht := integral_mono_measure hm (Eventually.of_forall fun _ => h.straight_nonneg _)
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_map hr hf.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul,
    ← intervalIntegral.integral_of_le hc] at ht
  rw [mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left (h.radius_bound ha hc t) hd)

end UniqueCFT.Entropy.Sweep.StripEntropy
end
