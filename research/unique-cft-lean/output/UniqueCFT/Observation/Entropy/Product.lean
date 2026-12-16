module

public import UniqueCFT.Observation.FiniteDifference.Covariance
public import Mathlib.MeasureTheory.Integral.Prod

/-! Conditioning the reference measure. Reweighting an exterior record
before taking its product with the interior reference gives the same
joint law as multiplying by the exterior factor on the full space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {Ω B Y : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace Y]
variable {Γ : Measure Ω} {ν : Measure B} {μ : Measure Y}

/-- Push a density through a map which preserves the reference measures.
A measurable inverse is not needed. -/
theorem measurePreserving_densityMeasure {T : Ω → B} (hT : MeasurePreserving T Γ ν)
    {g : B → ℝ} {G : Ω → ℝ} (hg : AEMeasurable g ν)
    (hG : ∀ᵐ x ∂Γ, G x = g (T x)) :
    MeasurePreserving T (densityMeasure Γ G) (densityMeasure ν g) := by
  have hm := hg.ennreal_ofReal
  have he : (fun x => ENNReal.ofReal (G x)) =ᵐ[Γ] (hm.mk _ ∘ T) := by
    filter_upwards [hG, hT.quasiMeasurePreserving.ae hm.ae_eq_mk] with x hx he
    rw [hx, Function.comp_apply]
    exact he
  refine ⟨hT.measurable, ?_⟩
  rw [densityMeasure, densityMeasure, withDensity_congr_ae he, withDensity_congr_ae hm.ae_eq_mk]
  ext s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
    withDensity_apply _ hs]
  exact hT.setLIntegral_comp_preimage hs hm.measurable_mk

variable [SFinite μ]

/-- A conditional positive density determines a joint positive density
against the product of the exterior probability and interior reference. -/
theorem isDensity_prod [IsProbabilityMeasure ν] {g : B × Y → ℝ}
    (hg : Measurable g) (h : ∀ᵐ b ∂ν, IsDensity μ (fun y => g (b, y))) :
    IsDensity (ν.prod μ) g := by
  have hp : ∀ᵐ z ∂ν.prod μ, 0 < g z := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const hg)]
    exact h.mono fun _ hb => hb.positive
  have hi : Integrable g (ν.prod μ) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr
      ⟨h.mono fun _ hb => hb.integrable, (integrable_const (1 : ℝ)).congr ?_⟩
    filter_upwards [h] with b hb
    refine hb.integral_eq_one.symm.trans (integral_congr_ae ?_)
    filter_upwards [hb.positive] with y hy using (Real.norm_of_nonneg hy.le).symm
  refine ⟨hp, hi, ?_⟩
  rw [integral_prod g hi, integral_congr_ae
    (show (fun b => ∫ y, g (b, y) ∂μ) =ᵐ[ν] fun _ => (1 : ℝ) from
      h.mono fun _ hb => hb.integral_eq_one)]
  simp

/-- Exterior reweighting can be moved into the reference measure. -/
theorem densityMeasure_prod {a : B → ℝ} {g : B × Y → ℝ}
    (ha : IsDensity ν a) (hg : AEMeasurable g (ν.prod μ)) :
    densityMeasure (ν.prod μ) (fun z => a z.1 * g z) =
      densityMeasure ((densityMeasure ν a).prod μ) g := by
  have hf : AEMeasurable (fun z : B × Y => ENNReal.ofReal (a z.1)) (ν.prod μ) :=
    ha.integrable.aemeasurable.ennreal_ofReal.comp_fst
  rw [densityMeasure, densityMeasure, densityMeasure, prod_withDensity_left₀
    ha.integrable.aemeasurable.ennreal_ofReal, ← withDensity_mul₀ hf hg.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha.positive] with z hz
  exact ENNReal.ofReal_mul hz.le

/-- Split a weighted observation into exterior and interior coordinates.
The law of the exterior record is the weighted one. -/
theorem measurePreserving_densityMeasure_prod {T : Ω → B × Y}
    (hT : MeasurePreserving T Γ (ν.prod μ)) {a : B → ℝ} {g : B × Y → ℝ} {G : Ω → ℝ}
    (ha : IsDensity ν a) (hg : AEMeasurable g (ν.prod μ))
    (hG : ∀ᵐ x ∂Γ, G x = a (T x).1 * g (T x)) :
    MeasurePreserving T (densityMeasure Γ G) (densityMeasure ((densityMeasure ν a).prod μ) g) := by
  rw [← densityMeasure_prod ha hg]
  exact measurePreserving_densityMeasure hT (ha.integrable.aemeasurable.comp_fst.mul hg) hG

end UniqueCFT.Observation
end
