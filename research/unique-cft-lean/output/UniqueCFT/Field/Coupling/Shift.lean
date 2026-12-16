module

public import UniqueCFT.Field.Coupling.Local
public import UniqueCFT.Field.MomentDetermination
import IsingI.Moments
import NonzeroQFT.HankelPacket
import NonzeroQFT.EuclideanTranslationTest

/-!
# Spatial translations on the field probability space

Translating each test by v gives a measurable change of field samples.
Preservation of every subsequential law follows from the exponential
moments on compact tests and stationarity of the lattice limit moments.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (continuous_schwartz_shift translationInvariantMoments_of_tangent shiftProbe)
open scoped Topology

/-- Translation by t along the first, Euclidean-time coordinate. -/
def timeTranslate (t : ℝ) (x : Point 2) := x + Pi.single 0 t

/-- The field transform acts on observables by moving their supports by v. -/
def shift (v : Point 2) : TemperedField →L[ℝ] TemperedField :=
  ContinuousLinearMap.precomp ℝ (SchwartzMap.compSubConstCLM ℝ v)

theorem shift_apply (v : Point 2) (ω : TemperedField) (f : RealTest) :
    shift v ω f = ω (f.compSubConstCLM ℝ v) := rfl

@[simp] theorem shift_zero (ω : TemperedField) : shift 0 ω = ω := by
  ext f
  rw [shift_apply, SchwartzMap.compSubConstCLM_zero]
  rfl

theorem continuous_real_shift (f : RealTest) :
    Continuous (fun v : Point 2 => f.compSubConstCLM ℝ v) := by
  let L : SchwartzMap (Point 2) ℂ →L[ℝ] RealTest := SchwartzMap.postcompCLM Complex.reCLM
  exact L.continuous.comp (continuous_schwartz_shift (f.postcompCLM Complex.ofRealCLM))

theorem continuous_shift_eval (ω : TemperedField) (f : RealTest) :
    Continuous (fun v : Point 2 => shift v ω f) :=
  ω.continuous.comp (continuous_real_shift f)

theorem measurable_shift_local (v : Point 2) (U : Set (Point 2)) :
    @Measurable TemperedField TemperedField (localField ((fun x => x + v) '' U)) (localField U)
      (shift v) := by
  let _ : MeasurableSpace TemperedField := localField ((fun x => x + v) '' U)
  refine measurable_localField fun f hf hU => ?_
  let e := Homeomorph.subRight v
  have hh : HasCompactSupport ⇑(f.compSubConstCLM ℝ v) := hf.comp_homeomorph e
  refine measurable_eval hh ?_
  change tsupport (⇑f ∘ ⇑e) ⊆ _
  rw [tsupport_comp_eq_preimage]
  intro x hx
  exact ⟨x - v, hU hx, sub_add_cancel _ _⟩

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem shift_power (hμ : IsSubsequentialScalingLimit ν p a μ) (v : Point 2)
    (f : RealTest) (n : ℕ) :
    (∫ ω : TemperedField, (shift v ω f)^n ∂μ.toMeasure) =
      ∫ ω : TemperedField, (ω f)^n ∂μ.toMeasure := by
  have h := translationInvariantMoments_of_tangent ν (IsingI.asProbe p) hμ.1
    (IsingI.weighted_growth ν p hμ.1) (IsingI.mixed_moments_converge ν p a μ hμ).1
  simpa only [ConstructiveQFT.Model.Ising3D.ScalingLimit.mixedMoment,
    Fin.prod_const, shiftProbe, shift_apply] using h n (fun _ => f) v

theorem shift_preserving (hμ : IsSubsequentialScalingLimit ν p a μ) (v : Point 2) :
    MeasurePreserving (shift v) μ.toMeasure μ.toMeasure := by
  have hh := (shift v).continuous.measurable
  suffices he : μ.map (shift v) = μ from
    ⟨hh, congrArg ProbabilityMeasure.toMeasure he⟩
  apply field_law_ext_of_compact_characteristic
  intro f hf
  have hg : HasCompactSupport ⇑(f.compSubConstCLM ℝ v) :=
    hf.comp_homeomorph (Homeomorph.subRight v)
  have he : fieldCharacteristic (μ.map (shift v)) f =
      fieldCharacteristic μ (f.compSubConstCLM ℝ v) := by
    have hc : Continuous (fun ω : TemperedField => Complex.exp ((ω f : ℂ) * Complex.I)) := by
      fun_prop
    rw [fieldCharacteristic, ProbabilityMeasure.toMeasure_map,
      integral_map hh.aemeasurable hc.measurable.aestronglyMeasurable]
    rfl
  rw [he]
  refine (fieldCharacteristic_hasSum hμ hg).unique ((fieldCharacteristic_hasSum hμ hf).congr_fun ?_)
  intro n
  rw [← shift_power hμ v f n]
  rfl

end UniqueCFT.Coupling

end
