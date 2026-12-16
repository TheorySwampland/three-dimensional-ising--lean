module

public import UniqueCFT.Field.Law
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! The characteristic functional is a bounded family of continuous
observables on field laws. Compactly supported tests already separate all laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory BoundedContinuousFunction QFTModel.Ising3D
open scoped Topology

/-- The characteristic functional of a random real tempered distribution. -/
def fieldCharacteristic (μ : FieldLaw) (f : RealTest) : ℂ :=
  ∫ ω : TemperedField, Complex.exp ((ω f : ℂ) * Complex.I) ∂μ.toMeasure

/-- Multiplying the test by a scalar varies the Fourier parameter of the marginal. -/
theorem fieldCharacteristic_smul (μ : FieldLaw) (f : RealTest) (t : ℝ) :
    fieldCharacteristic μ (t • f) = charFun (μ.toMeasure.map (fun ω => ω f)) t := by
  have hg : Continuous (fun x : ℝ => Complex.exp ((t : ℂ) * x * Complex.I)) := by fun_prop
  rw [charFun_apply_real, integral_map (continuous_eval_const f).measurable.aemeasurable
    hg.measurable.aestronglyMeasurable]
  simp only [fieldCharacteristic, map_smul, smul_eq_mul, Complex.ofReal_mul]

theorem fieldCharacteristic_eq_charFun (μ : FieldLaw) (f : RealTest) :
    fieldCharacteristic μ f = charFun (μ.toMeasure.map (fun ω => ω f)) 1 := by
  simpa only [one_smul] using fieldCharacteristic_smul μ f 1

theorem norm_fieldCharacteristic_le_one (μ : FieldLaw) (f : RealTest) :
    ‖fieldCharacteristic μ f‖ ≤ 1 := by
  rw [fieldCharacteristic_eq_charFun]
  let ρ := μ.map (fun ω => ω f)
  simpa only [ρ, ProbabilityMeasure.toMeasure_map] using
    (norm_charFun_le_one (μ := ρ.toMeasure) (1 : ℝ))

/-- Weak convergence of field laws implies convergence of each Fourier observable. -/
theorem continuous_fieldCharacteristic (f : RealTest) :
    Continuous (fun μ => fieldCharacteristic μ f) := by
  rw [continuous_iff_continuousAt]
  intro μ
  have hx : Continuous (fun ω : TemperedField => ω f) := continuous_eval_const f
  have hc := (ProbabilityMeasure.continuous_map hx).continuousAt (x := μ)
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hc
    (innerProbChar (1 : ℝ))
  simpa only [ContinuousAt, fieldCharacteristic_eq_charFun,
    charFun_eq_integral_innerProbChar, ProbabilityMeasure.toMeasure_map] using ht

/-- Continuity in the Schwartz test uses pointwise continuity of every distribution. -/
theorem continuous_fieldCharacteristic_test (μ : FieldLaw) : Continuous (fieldCharacteristic μ) := by
  unfold fieldCharacteristic
  refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const 1) ?_
  · intro f
    have hc : Continuous (fun ω : TemperedField => ω f) := continuous_eval_const f
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hc).mul continuous_const)).measurable.aestronglyMeasurable
  · exact fun _ => Filter.Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  · exact Filter.Eventually.of_forall fun ω =>
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ω.continuous).mul continuous_const)

variable {μ η : FieldLaw}

/-- The characteristic functional determines the full field law. -/
theorem field_law_ext_of_characteristic
    (h : ∀ f : RealTest, fieldCharacteristic μ f = fieldCharacteristic η f) : μ = η := by
  apply field_law_ext_of_marginals
  intro f
  apply Measure.ext_of_charFun
  funext t
  rw [← fieldCharacteristic_smul, ← fieldCharacteristic_smul, h]

/-- Compactly supported real Schwartz tests suffice for uniqueness. -/
theorem field_law_ext_of_compact_characteristic
    (h : ∀ f : RealTest, HasCompactSupport (⇑f) →
      fieldCharacteristic μ f = fieldCharacteristic η f) : μ = η := by
  apply field_law_ext_of_characteristic
  exact congrFun (Continuous.ext_on SchwartzMap.dense_hasCompactSupport
    (continuous_fieldCharacteristic_test μ) (continuous_fieldCharacteristic_test η) (fun f hf => h f hf))

end UniqueCFT
end
