module

public import UniqueCFT.Selection.Loop.LabelExp
public import UniqueCFT.Geometry.LoopReading
import Mathlib.MeasureTheory.Group.LIntegral

/-! A finite common measure for the two radius flows. The weight used
as the length of a trajectory is absent from this measure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Real Set Filter Geometry
open scoped ENNReal

namespace Loop

abbrev RollPoint := (ℝ × ℝ) × (ℝ × ℝ)

def phases : Set ℝ := Ioc (3*angleWidth) (4*angleWidth)

theorem phases_bound {ψ : ℝ} (h : ψ ∈ phases) : ψ ∈ Icc 0 (π/2) := by
  change 3*(π/8) < ψ ∧ ψ ≤ 4*(π/8) at h
  exact ⟨by linarith [pi_pos,h.1],by linarith [h.2]⟩

theorem contacts_finite : IsFiniteMeasure (volume.restrict contacts) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact contacts_compact.measure_lt_top⟩

theorem phases_finite : IsFiniteMeasure (volume.restrict phases) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

def rollPoint (t : ℝ) (q : ((ℝ × ℝ) × ℝ) × ℝ) : RollPoint :=
  ((q.1.2 - t,q.2),Prod.map exp exp q.1.1)

theorem shift_center (φ : ℝ → ℝ) (t : ℝ) :
    (shiftLaw φ t).map (· - t) = shiftLaw φ 0 := by
  have hm : Measurable (fun u : ℝ => u - t) := measurable_id'.sub_const _
  ext A hA
  rw [Measure.map_apply hm hA, shiftLaw, shiftLaw, withDensity_apply _ (hA.preimage hm),
    withDensity_apply _ hA, ← lintegral_indicator (hA.preimage hm), ← lintegral_indicator hA,
    ← lintegral_add_right_eq_self (A.indicator fun x => ENNReal.ofReal (φ (x-0))) (-t)]
  apply lintegral_congr
  intro x
  simp only [Set.indicator,sub_zero]
  rfl

end Loop

namespace AngularProbe

open Loop

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] (Q : AngularProbe P Ω)

def rollBase := (shiftLaw Q.φ 0).prod (volume.restrict phases)

def rollLaw := Q.rollBase.prod (volume.restrict contacts)

theorem rollBase_finite : IsFiniteMeasure Q.rollBase := by
  have := phases_finite
  have := shift_probability Q.physical 0
  unfold rollBase
  infer_instance

theorem rollLaw_finite : IsFiniteMeasure Q.rollLaw := by
  have := contacts_finite
  have := Q.rollBase_finite
  unfold rollLaw
  infer_instance

theorem rollBase_ae :
    ∀ᵐ a ∂Q.rollBase, a.1 ∈ Icc (-1:ℝ) 1 ∧ a.2 ∈ phases := by
  have := phases_finite
  have ht : ∀ᵐ v ∂shiftLaw Q.φ 0, v ∈ Icc (-1:ℝ) 1 := by
    simp only [shiftLaw,sub_zero]
    apply (ae_withDensity_iff Q.physical.time.smooth.continuous.measurable.ennreal_ofReal).mpr
    filter_upwards with v hv
    have h : |v| < 1 := by
      by_contra! hn
      simp [(Q.physical.time.zero v hn).1] at hv
    exact abs_le.mp h.le
  exact (Measure.quasiMeasurePreserving_fst.ae ht).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))

theorem rollLaw_ae :
    ∀ᵐ a ∂Q.rollLaw, (a.1.1 ∈ Icc (-1:ℝ) 1 ∧ a.1.2 ∈ phases) ∧ a.2 ∈ contacts := by
  have := contacts_finite
  exact (Measure.quasiMeasurePreserving_fst.ae Q.rollBase_ae).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))

variable {Q}

theorem Centered.pair_law (h : Q.Centered) :
    (labelLaw P.a P.b Q.χ).map (Prod.map exp exp) =
    (volume.restrict contacts).withDensity (fun z => ENNReal.ofReal (Q.pairDensity z)) := by
  rw [h.labels, ← restrict_withDensity (show MeasurableSet contacts from measurableSet_Icc)]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_withDensity_iff Q.pairDensity_smooth.continuous.measurable.ennreal_ofReal).mpr
  filter_upwards with z hz
  exact h.pairDensity_mem (ENNReal.ofReal_pos.mp (pos_of_ne_zero hz)).ne'

theorem Centered.roll_map (h : Q.Centered) (t : ℝ) :
    MeasurePreserving (rollPoint t)
      ((testedRadii P.a P.b Q.φ Q.χ t).prod (volume.restrict phases))
      (Q.rollLaw.withDensity (fun a => ENNReal.ofReal (Q.pairDensity a.2))) := by
  have := phases_finite
  have := contacts_finite
  have := shift_probability Q.physical t
  have := shift_probability Q.physical 0
  have := Q.physical.label.probability Q.physical.label_nonneg
  let m := (labelLaw P.a P.b Q.χ).map (Prod.map exp exp)
  let g := Prod.map (Prod.map exp exp) (fun u : ℝ => u - t)
  have hg : Measurable g := (continuous_exp.measurable.prodMap continuous_exp.measurable).prodMap
    (measurable_id'.sub_const t)
  have hm : (testedRadii P.a P.b Q.φ Q.χ t).map g = m.prod (shiftLaw Q.φ 0) := by
    rw [tested_prod Q.physical]
    unfold g
    rw [← Measure.map_prod_map _ _ (continuous_exp.measurable.prodMap continuous_exp.measurable)
      (measurable_id'.sub_const t),shift_center]
  have ht : MeasurePreserving (Prod.map g id)
      ((testedRadii P.a P.b Q.φ Q.χ t).prod (volume.restrict phases))
      ((m.prod (shiftLaw Q.φ 0)).prod (volume.restrict phases)) :=
    ⟨hg.prodMap measurable_id,by rw [← Measure.map_prod_map _ _ hg measurable_id,hm,Measure.map_id]⟩
  rw [rollLaw, ← prod_withDensity_right Q.pairDensity_smooth.continuous.measurable.ennreal_ofReal,
    ← h.pair_law]
  exact Measure.measurePreserving_swap.comp
    ((measurePreserving_prodAssoc m (shiftLaw Q.φ 0) (volume.restrict phases)).comp ht)

end AngularProbe
end UniqueCFT.Selection
end
