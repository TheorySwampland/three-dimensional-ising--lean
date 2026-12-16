module

public import UniqueCFT.Lattice.Loop.ContactScale
public import UniqueCFT.Selection.Loop.Column
public import UniqueCFT.Selection.Loop.RelabelLaw
public import UniqueCFT.Geometry.LoopRoll
import Mathlib.MeasureTheory.Group.Integral

/-!
Translate the time sample together with the central mesh. All physical
radii stay unchanged on this coupling, including the clamped extension
outside the support of the label law.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Filter Set Real Loop UniqueCFT.Geometry Entropy Entropy.Sweep Entropy.Sweep.ArcLoop

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} (Q : AngularProbe P Ω)
    {S : Finset Site → ℝ} {M : ℝ}

def baseLaw : Measure (Sample Ω) := physicalLaw P.a P.b Q.φ Q.χ 0 Q.μ

instance baseLaw_probability : IsProbabilityMeasure Q.baseLaw := by
  have := Q.probability
  exact Q.physical.probability 0 Q.μ

def shiftSample (t : ℝ) (z : Sample Ω) : Sample Ω := ((z.1.1,z.1.2+t),z.2)

theorem shift_preserving (t : ℝ) :
    MeasurePreserving (shiftSample t) Q.baseLaw (physicalLaw P.a P.b Q.φ Q.χ t Q.μ) := by
  have := Q.probability
  have := shift_probability Q.physical 0
  have ha := measurePreserving_add_right (volume : Measure ℝ) t
  have he : (shiftLaw Q.φ 0).map (fun x => x+t) = shiftLaw Q.φ t := by
    have hm := (Q.physical.time.smooth.continuous.measurable.comp
      (measurable_id'.sub_const t)).ennreal_ofReal
    ext U hU
    rw [shiftLaw,shiftLaw,Measure.map_apply ha.measurable hU,
      withDensity_apply _ (ha.measurable hU),withDensity_apply _ hU]
    simpa only [Function.comp_apply,add_sub_cancel_right,sub_zero] using
      ha.setLIntegral_comp_preimage hU hm
  have hf : Measurable (Prod.map (id : ℝ × ℝ → ℝ × ℝ) (fun x : ℝ => x+t)) :=
    measurable_id.prodMap ha.measurable
  refine ⟨hf.prodMap measurable_id,?_⟩
  rw [baseLaw,physicalLaw,physicalLaw,tested_prod Q.physical,tested_prod Q.physical,
    show shiftSample (Ω := Ω) t = Prod.map (Prod.map id (fun x => x+t)) id from rfl,
    ← Measure.map_prod_map _ _ hf measurable_id,
    ← Measure.map_prod_map _ _ measurable_id ha.measurable,he,Measure.map_id,Measure.map_id]

omit [MeasurableSpace Ω] in
theorem shift_inner (t : ℝ) (z : Sample Ω) :
    innerRadius t (shiftSample t z) = innerRadius 0 z := by
  simp only [innerRadius,shiftSample,logRadii,sub_zero,add_right_comm z.1.2 t,
    add_sub_cancel_right]

omit [MeasurableSpace Ω] in
theorem shift_cap (t : ℝ) (z : Sample Ω) :
    capRadius t (shiftSample t z) = capRadius 0 z := by
  simp only [capRadius,innerRadius,shiftSample,logRadii,sub_zero,add_right_comm z.1.2 t,
    add_sub_cancel_right]

theorem shift_test {f : Sample Ω → ℝ} {u : ℝ} (t : ℝ)
    (h : Tested (physicalLaw P.a P.b Q.φ Q.χ t Q.μ) f u) :
    Tested Q.baseLaw (f ∘ shiftSample t) u := by
  have hp := Q.shift_preserving t
  refine ⟨hp.integrable_comp_of_integrable h.integrable,?_⟩
  rw [← hp.map_eq] at h
  exact (integral_map hp.measurable.aemeasurable h.integrable.aestronglyMeasurable).symm.trans h.value

theorem contact_test (h : LoopData P S M) (t : ℝ) :
    Tested Q.baseLaw (fun z => sampledContact S (exp t) (innerRadius 0 z) (capRadius 0 z))
      (Q.column h t).contact := by
  apply (Q.shift_test t (Q.column h t).contact_test).congr
  refine Eventually.of_forall fun z => ?_
  simp only [Function.comp_apply]
  rw [← shift_inner t z,← shift_cap t z]
  exact (sampledContact_eq h.entropy.site (exp_pos t) (inner_pos _ _) (cap_pos _ _)
    (Gap.scaled (exp_pos t) (cap_pos _ _) (cap_small _ _))).symm

end UniqueCFT.Selection.AngularProbe
end
