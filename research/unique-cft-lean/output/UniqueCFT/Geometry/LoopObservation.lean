module

public import UniqueCFT.Geometry.RepairObservation
public import UniqueCFT.Geometry.LoopReading

/-! Stability of the fixed-mesh observation bound under the original
sector average. This form allows an additional moving angular cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open MeasureTheory Set Filter

def sectorLaw : Measure ℝ := volume.restrict (Ioc (3 * angleWidth) (4 * angleWidth))

instance sectorLaw_finite : IsFiniteMeasure sectorLaw := by unfold sectorLaw; infer_instance

namespace Observed

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

theorem congr (hf : Observed μ f) (he : ∀ x, f x = g x) : Observed μ g :=
  (funext he : f = g) ▸ hf

theorem left (hf : Observed μ f) (ν : Measure ℝ) :
    Observed (μ.prod ν) (fun z => f z.1) := by
  obtain ⟨C,hc⟩ := hf.bounded
  exact ⟨hf.measurable.comp measurable_fst, C, Measure.quasiMeasurePreserving_fst.ae hc⟩

theorem angle {H : Ω → ℝ → ℝ} (hf : Observed (μ.prod sectorLaw) (Function.uncurry H)) :
    Observed μ (fun x => angleAverage (H x)) := by
  have hh (x : Ω) : angleAverage (H x) = angleWidth⁻¹ * ∫ t, H x t ∂sectorLaw := by
    rw [angleAverage, intervalIntegral.integral_of_le (by linarith [angleWidth_pos])]
    rfl
  simp_rw [hh]
  apply (const μ angleWidth⁻¹).mul
  refine ⟨hf.measurable.stronglyMeasurable.integral_prod_right.measurable, ?_⟩
  obtain ⟨C,hc⟩ := hf.bounded
  refine ⟨∫ _ : ℝ, C ∂sectorLaw, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with x hx
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_const C)
    (hx.mono fun _ h => by rw [Real.norm_eq_abs]; exact h)

end Observed

/-- With the exact balance, the last component of the loop test is
determined by the two disk terms, the common bulk and the two cap averages. -/
theorem LoopMeasurement.test_of_observed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {q : Ω → LoopMeasurement}
    (h : ∀ x, (q x).Balanced)
    (hb : Observed μ (fun x => (q x).read.bulk))
    (hu : Observed μ (fun x => (q x).read.upper))
    (hl : Observed μ (fun x => (q x).read.lower))
    (hi : Observed μ (fun x => (q x).read.inner))
    (ho : Observed μ (fun x => (q x).read.outer))
    (hp : Observed μ (fun x => (q x).read.pressure))
    (hd : Observed μ (fun x => (q x).read.base)) :
    ∃ m, LoopTest μ (fun x => (q x).read) m := by
  have ht : Observed μ (fun x => (q x).read.transfer) := by
    apply (hd.sub ((Observed.const μ (2 * Real.pi)).mul
      ((((Observed.const μ 2).mul hb).sub hu).sub hl))).congr
    intro x
    have he := balance_zero (h x)
    unfold LoopReading.balance at he
    linarith only [he]
  exact ⟨⟨_,_,_,_,_,_,_,_⟩, hb.tested, hu.tested, hl.tested, hi.tested, ho.tested,
    hp.tested, hd.tested, ht.tested⟩

end UniqueCFT.Geometry
end
