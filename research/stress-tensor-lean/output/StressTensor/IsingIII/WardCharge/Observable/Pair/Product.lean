module

public import Mathlib.MeasureTheory.Integral.Prod
import UniqueCFT.Entropy.Kosaki.ProductMeasure
import Mathlib.MeasureTheory.Measure.Real

/-! From a bound on two local events to integrability of products of
arbitrary real observables with finite first absolute moments. The
comparison constant does not depend on the observables. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} {U V : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {D : ℝ} {F G : Ω → ℝ}

/-- Compare the joint reading with independent copies of both marginals.
Only events from the two prescribed sigma algebras enter the bound. -/
theorem joint_law_le (hU : U ≤ mΩ) (hV : V ≤ mΩ) (hD : 0 ≤ D)
    (h : ∀ s t, MeasurableSet[U] s → MeasurableSet[V] t →
      P.real (s ∩ t) ≤ D * (P.real s * P.real t))
    (hF : Measurable[U] F) (hG : Measurable[V] G) :
    P.map (fun ω => (F ω, G ω)) ≤ ENNReal.ofReal D • (P.map F).prod (P.map G) := by
  have hm := hF.mono hU le_rfl
  have hn := hG.mono hV le_rfl
  let : IsFiniteMeasure (ENNReal.ofReal D • (P.map F).prod (P.map G)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine UniqueCFT.Entropy.Kosaki.measure_le_of_rectangles fun s t hs ht => ?_
  rw [Measure.map_apply (hm.prodMk hn) (hs.prod ht), smul_apply, smul_eq_mul, Measure.prod_prod,
    Measure.map_apply hm hs, Measure.map_apply hn ht]
  have hb := ENNReal.ofReal_le_ofReal (h _ _ (hF hs) (hG ht))
  rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
    measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at hb
  exact hb

/-- A uniform event bound controls the first moment of the product
without a second moment assumption or a sign restriction. -/
theorem pair_bound_of_events (hU : U ≤ mΩ) (hV : V ≤ mΩ) (hD : 0 ≤ D)
    (h : ∀ s t, MeasurableSet[U] s → MeasurableSet[V] t →
      P.real (s ∩ t) ≤ D * (P.real s * P.real t))
    (hF : Measurable[U] F) (hG : Measurable[V] G) (hfi : Integrable F P) (hgi : Integrable G P) :
    Integrable (fun ω => F ω * G ω) P ∧
      (∫ ω, |F ω * G ω| ∂P) ≤ D * (∫ ω, |F ω| ∂P) * (∫ ω, |G ω| ∂P) := by
  have hm := hF.mono hU le_rfl
  have hn := hG.mono hV le_rfl
  have h₁ : Integrable (fun x : ℝ => x) (P.map F) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr hfi
  have h₂ : Integrable (fun x : ℝ => x) (P.map G) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hn.aemeasurable).mpr hgi
  have hle := joint_law_le hU hV hD h hF hG
  have hp := (h₁.mul_prod h₂).smul_measure (c := ENNReal.ofReal D) ENNReal.ofReal_ne_top
  have hj := hp.mono_measure hle
  have hfg := (hm.prodMk hn).aemeasurable (μ := P)
  refine ⟨(integrable_map_measure hj.aestronglyMeasurable hfg).mp hj, ?_⟩
  have he := integral_mono_measure hle (.of_forall fun _ => abs_nonneg _) hp.abs
  rw [integral_map hfg hj.abs.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal hD, smul_eq_mul] at he
  simp only [abs_mul, integral_prod_mul (fun x : ℝ => |x|) (fun x : ℝ => |x|)] at he
  rw [integral_map hm.aemeasurable h₁.abs.aestronglyMeasurable,
    integral_map hn.aemeasurable h₂.abs.aestronglyMeasurable, ← mul_assoc] at he
  simpa only [abs_mul] using he

end StressTensor.IsingIII.WardCharge.Observable
end
