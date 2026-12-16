module

public import UniqueCFT.Lattice.Loop.ContactRatio
public import UniqueCFT.Selection.Kernel.Radius
import Mathlib.Tactic.Linarith

/-! For fixed labels the logarithmic central scale is a translate
of the time variable. Thus every positive rational perturbation of
the relative width samples a good physical radius, simultaneously. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Filter Set Real Loop

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}

theorem label_shift (Q : AngularProbe P Ω) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    QuasiMeasurePreserving (fun z => z.2 + g z.1)
      (testedRadii P.a P.b Q.φ Q.χ 0) volume := by
  have := shift_probability Q.physical 0
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => z.2 + g z.1) :=
    measurable_snd.add (hg.comp measurable_fst)
  refine ⟨hm.aemeasurable,Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA hn
  rw [tested_prod Q.physical,Measure.map_apply hm hA,Measure.prod_apply (hm hA)]
  refine le_antisymm ((lintegral_mono ?_).trans_eq
    ((lintegral_const 0).trans (zero_mul _))) zero_le
  intro x
  have ha : shiftLaw Q.φ 0 ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _
  exact (ha ((measurePreserving_add_right (volume : Measure ℝ) (g x)).quasiMeasurePreserving.preimage_null hn)).le

def centerFactor (x : ℝ × ℝ) := (exp x.1 + exp x.2) / 2

theorem centerFactor_pos (x : ℝ × ℝ) : 0 < centerFactor x :=
  half_pos (add_pos (exp_pos _) (exp_pos _))

omit [MeasurableSpace Ω] in
theorem centerFactor_eq {z : Sample Ω}
    (h : LoopRange ((logRadii z.1).1 - 0, (logRadii z.1).2 - 0)) :
    innerRadius 0 z + capRadius 0 z = exp z.1.2 * centerFactor z.1.1 := by
  rw [cap_eq h]
  simp only [innerRadius,centerFactor,logRadii,sub_zero,exp_add]
  ring

omit [MeasurableSpace Ω] in
theorem width_lower (z : Sample Ω) : 1/4 < relativeWidth z := by
  apply (lt_div_iff₀ (add_pos (inner_pos 0 z) (cap_pos 0 z))).mpr
  linarith only [cap_large 0 z,cap_pos 0 z]

theorem localRadii.ae_rational (h : Q.localRadii) {p : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), p r) :
    ∀ᵐ z ∂Q.baseLaw, ∀ a : ℚ, 0 < relativeWidth z + a →
      p ((innerRadius 0 z + capRadius 0 z) * (relativeWidth z + a)) := by
  have := Q.probability
  refine ae_all_iff.mpr fun a => ?_
  let g (x : ℝ × ℝ) := log (centerFactor x * (labelWidth x + a))
  have hg : Measurable g := by unfold g centerFactor labelWidth; fun_prop
  have hh := (Q.label_shift hg).ae (ae_exp_iff.mpr hp)
  unfold baseLaw physicalLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((h 0).and hh)] with z hz hpos
  rw [relativeWidth_eq hz.1] at hpos
  have he : 0 < centerFactor z.1.1 * (labelWidth z.1.1 + a) :=
    mul_pos (centerFactor_pos _) hpos
  have ht : p (exp (z.1.2 + log (centerFactor z.1.1 * (labelWidth z.1.1 + a)))) := hz.2
  rw [exp_add,exp_log he,← mul_assoc] at ht
  rwa [centerFactor_eq hz.1,relativeWidth_eq hz.1]

end UniqueCFT.Selection.AngularProbe
end
