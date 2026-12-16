module

public import UniqueCFT.Lattice.Loop.ContactLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Relative width has no atoms. The two logarithmic labels have a density
in a square. On each vertical line the unmodified width is strictly
decreasing, and clamping agrees with that formula almost surely.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Filter Set Real Loop

def labelWidth (z : ℝ × ℝ) := (exp z.1 - exp z.2) / (exp z.1 + exp z.2)

theorem labelWidth_injective (x : ℝ) : Function.Injective (fun y => labelWidth (x,y)) := by
  intro y z he
  have h := (div_eq_div_iff (add_pos (exp_pos x) (exp_pos y)).ne'
    (add_pos (exp_pos x) (exp_pos z)).ne').mp he
  apply exp_injective
  apply mul_left_cancel₀ (exp_pos x).ne'
  linarith only [h]

theorem labelWidth_ae {a b : ℝ} (hab : a < b) {Z : Set ℝ} (hZ : Z.Countable) :
    ∀ᵐ z ∂labelSquare a b, labelWidth z ∉ Z := by
  have := uniformLabel.probability hab
  have hm : Measurable labelWidth := by unfold labelWidth; fun_prop
  apply (Measure.ae_prod_iff_ae_ae (p := fun z => labelWidth z ∉ Z)
    (hm hZ.measurableSet).compl).mpr
  refine Eventually.of_forall fun x => uniformLabel.ae_iff.mpr (ae_restrict_of_ae ?_)
  have hx : ((fun y => labelWidth (x,y)) ⁻¹' Z).Countable :=
    hZ.preimage (labelWidth_injective x)
  rw [ae_iff]
  simp only [not_not]
  exact hx.measure_zero volume

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}

def relativeWidth (z : Sample Ω) := capRadius 0 z / (innerRadius 0 z + capRadius 0 z)

omit [MeasurableSpace Ω] in
theorem relativeWidth_eq {z : Sample Ω}
    (h : LoopRange ((logRadii z.1).1 - 0, (logRadii z.1).2 - 0)) :
    relativeWidth z = labelWidth z.1.1 := by
  have hr := cap_pos 0 z
  have hd := (add_pos (inner_pos 0 z) hr).ne'
  apply (div_eq_div_iff hd (add_pos (exp_pos z.1.1.1) (exp_pos z.1.1.2)).ne').mpr
  rw [cap_eq h]
  simp only [innerRadius,logRadii,sub_zero,exp_add]
  ring

theorem localRadii.ae_width (h : Q.localRadii) {Z : Set ℝ} (hZ : Z.Countable) :
    ∀ᵐ z ∂Q.baseLaw, relativeWidth z ∈ Ioo 0 (2/3) ∧ relativeWidth z ∉ Z ∧
      innerRadius 0 z ∈ Ioo (1/4) 6 ∧ capRadius 0 z ∈ Ioo (1/4) 6 := by
  have := Q.probability
  have := shift_probability Q.physical 0
  have hh : labelLaw P.a P.b Q.χ ≪ labelSquare P.a P.b :=
    withDensity_absolutelyContinuous _ _
  have hw : ∀ᵐ z ∂testedRadii P.a P.b Q.φ Q.χ 0, labelWidth z.1 ∉ Z := by
    rw [tested_prod Q.physical]
    exact Measure.quasiMeasurePreserving_fst.ae
      (hh.ae_le (labelWidth_ae Q.physical.label.width hZ))
  unfold baseLaw physicalLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((h 0).and hw)] with z hz
  obtain ⟨hr,hw'⟩ := hz
  have he : capRadius 0 z = _ := cap_eq hr
  refine ⟨⟨div_pos (cap_pos _ _) (add_pos (inner_pos _ _) (cap_pos _ _)),?_⟩,
    (relativeWidth_eq hr).symm ▸ hw',hr.2.1,by rw [he]; exact hr.2.2.1⟩
  have hx : 1/2 < innerRadius 0 z / capRadius 0 z := by rw [he]; exact hr.2.2.2.1
  apply (div_lt_iff₀ (add_pos (inner_pos 0 z) (cap_pos 0 z))).mpr
  linarith only [(lt_div_iff₀ (cap_pos 0 z)).mp hx]

end UniqueCFT.Selection.AngularProbe
end
