module

public import UniqueCFT.Selection.Loop.Relabel
public import UniqueCFT.Selection.Loop.Marginal
public import UniqueCFT.Selection.Loop.Cutoff
import Mathlib.MeasureTheory.Group.Integral

/-! The inner contact can use the same work budget as the exit.
The chosen label density on the outer pair is sent to a uniformly
bounded density on the inner pair. Time and angle do not change. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Real Set
open scoped ENNReal

namespace Loop

variable {a b B : ℝ} {χ : ℝ × ℝ → ℝ}

theorem label_push (h : LabelTest χ a b B) (hp : ∀ᵐ z ∂labelLaw a b χ, z ∈ valid a b) :
    (labelLaw a b χ).map innerLabels ≤ ENNReal.ofReal B • labelSquare a b := by
  have he := Measure.restrict_eq_self_of_ae_mem hp
  rw [← he]
  apply (Measure.map_mono (Measure.restrict_mono Subset.rfl (label_upper h))
    measurable_innerLabels).trans
  rw [Measure.restrict_smul, Measure.map_smul _ measurable_innerLabels.aemeasurable]
  exact Measure.le_iff.mpr fun A hA => mul_le_mul_right (Measure.le_iff.mp (label_bound h.width) A hA) _

def shiftLaw (φ : ℝ → ℝ) (t : ℝ) :=
  (volume : Measure ℝ).withDensity (fun u => ENNReal.ofReal (φ (u-t)))

theorem shift_probability {φ : ℝ → ℝ} (hd : PhysicalDensity φ χ a b B) (t : ℝ) :
    IsProbabilityMeasure (shiftLaw φ t) := by
  have hi : Integrable (fun u => φ (u-t)) :=
    (measurePreserving_add_right (volume : Measure ℝ) (-t)).integrable_comp_of_integrable
      hd.time.integrable
  constructor
  rw [shiftLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => hd.time_nonneg _),
    integral_sub_right_eq_self, hd.time.integral, ENNReal.ofReal_one]

theorem tested_prod {φ : ℝ → ℝ} (hd : PhysicalDensity φ χ a b B) (t : ℝ) :
    testedRadii a b φ χ t = (labelLaw a b χ).prod (shiftLaw φ t) := by
  have := labelSquare.probability hd.label.width
  have hm : Measurable (fun u : ℝ => ENNReal.ofReal (φ (u-t))) :=
    (hd.time.smooth.continuous.measurable.comp (measurable_id'.sub_const _)).ennreal_ofReal
  rw [labelLaw, shiftLaw, prod_withDensity hd.label.measurable.ennreal_ofReal hm]
  unfold testedRadii radiusWeight radiusLaw observationLaw
  congr 1
  funext z
  rw [mul_comm, ENNReal.ofReal_mul (hd.time_nonneg _), mul_comm]

theorem flat_density {φ : ℝ → ℝ} (hd : PhysicalDensity φ χ a b B) :
    PhysicalDensity φ (fun _ => 1) a b 1 := by
  have := labelSquare.probability hd.label.width
  exact ⟨hd.time, ⟨hd.label.width,zero_le_one,measurable_const,by simp,
    Eventually.of_forall fun _ => by simp⟩,hd.time_nonneg,Eventually.of_forall fun _ => zero_le_one⟩

end Loop

namespace AngularProbe

open Loop

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} (Q : AngularProbe P Ω)

def relabel (z : Sample Ω) : Sample Ω := ((innerLabels z.1.1,z.1.2),z.2)

theorem measurable_relabel : Measurable (relabel (Ω := Ω)) :=
  ((measurable_innerLabels.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd

def innerSupport : Prop := ∀ᵐ z ∂labelLaw P.a P.b Q.χ, z ∈ valid P.a P.b

def flatLaw (t : ℝ) := physicalLaw P.a P.b Q.φ (fun _ => 1) t Q.μ

theorem relabel_law (h : Q.innerSupport) (t : ℝ) :
    (physicalLaw P.a P.b Q.φ Q.χ t Q.μ).map relabel ≤
      ENNReal.ofReal Q.labelBound • Q.flatLaw t := by
  have := Q.probability
  have := shift_probability Q.physical t
  have h₁ := label_push Q.physical.label h
  have he : labelLaw P.a P.b (fun _ => 1) = labelSquare P.a P.b := by
    simp only [labelLaw, ENNReal.ofReal_one, withDensity_const, one_smul]
  rw [flatLaw, physicalLaw, physicalLaw, tested_prod Q.physical, tested_prod (flat_density Q.physical),
    he, show relabel (Ω := Ω) = Prod.map (Prod.map innerLabels id) id from rfl,
    ← Measure.map_prod_map _ _ (measurable_innerLabels.prodMap measurable_id) measurable_id,
    ← Measure.map_prod_map _ _ measurable_innerLabels measurable_id, Measure.map_id, Measure.map_id,
    ← Measure.prod_smul_left, ← Measure.prod_smul_left]
  exact Measure.prod_mono (Measure.prod_mono h₁ le_rfl) le_rfl

end AngularProbe
end UniqueCFT.Selection
end
