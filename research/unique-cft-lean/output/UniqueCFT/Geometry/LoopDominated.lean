module

public import UniqueCFT.Geometry.LoopSine

/-! Transport of absolute test errors under maps of sample spaces.
The comparison constant and the density bound are independent of the
limit filter. No reverse absolute continuity is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.TestedNull

open Filter MeasureTheory
open scoped Topology ENNReal

variable {ι Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {l : Filter ι}
    {μ : ι → Measure Ω} {ν : ι → Measure Ξ} {p : ι → Ω → Ξ}
    {f : ι → Ω → ℝ} {g : ι → Ξ → ℝ} {C D : ℝ}

theorem of_map (hg : TestedNull l ν g) (hp : ∀ i, Measurable (p i)) (hC : 0 ≤ C)
    (hd : ∀ i, (μ i).map (p i) ≤ ENNReal.ofReal C • ν i) (hD : 0 ≤ D)
    (hm : ∀ i, Measurable (g i)) (hn : ∀ i x, 0 ≤ g i x)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i, ∀ᵐ x ∂μ i, |f i x| ≤ D * g i (p i x)) :
    TestedNull l μ f := by
  have hi : ∀ᶠ i in l, Integrable (fun x => D * g i (p i x)) (μ i) ∧
      (∫ x, D * g i (p i x) ∂μ i) ≤ D * (C * ∫ y, g i y ∂ν i) := by
    filter_upwards [hg.finite] with i hi
    have hu := hi.smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
    have hv := (hu.mono_measure (hd i)).comp_measurable (hp i)
    refine ⟨hv.const_mul D, ?_⟩
    rw [integral_const_mul, ← integral_map (hp i).aemeasurable (hm i).aestronglyMeasurable]
    apply mul_le_mul_of_nonneg_left _ hD
    apply (integral_mono_measure (hd i) (Eventually.of_forall (hn i)) hu).trans_eq
    rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul]
  refine ⟨hi.mono fun i h => h.1.mono' (hf i).aestronglyMeasurable
    ((hb i).mono fun _ hx => by rwa [Real.norm_eq_abs]), ?_⟩
  have ht := Tendsto.const_mul D (Tendsto.const_mul C hg.small)
  rw [mul_zero,mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [hi] with i h
  exact (norm_integral_le_of_norm_le h.1
    ((hb i).mono fun _ hx => by rwa [Real.norm_eq_abs])).trans h.2

end UniqueCFT.Geometry.TestedNull
end
