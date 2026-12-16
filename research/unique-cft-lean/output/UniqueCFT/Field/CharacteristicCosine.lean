module

public import UniqueCFT.Field.MomentDeterminationPositive
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! A bounded, real-valued and separating family for the Ising limit laws.
Spin reversal and compact-test moment determinacy allow nonnegative tests only. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ComplexConjugate

/-- The cosine observable of one smeared field, bounded by one in every law. -/
def fieldCosine (μ : FieldLaw) (f : RealTest) : ℝ :=
  (fieldCharacteristic μ f).re

theorem fieldCosine_eq_integral (μ : FieldLaw) (f : RealTest) :
    fieldCosine μ f = ∫ ω : TemperedField, Real.cos (ω f) ∂μ.toMeasure := by
  have he : Continuous (fun ω : TemperedField => Complex.exp ((ω f : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_eval_const f)).mul continuous_const)
  have hi : Integrable (fun ω : TemperedField => Complex.exp ((ω f : ℂ) * Complex.I))
      μ.toMeasure :=
    (integrable_const (1 : ℝ)).mono' he.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  simpa only [fieldCosine, fieldCharacteristic, RCLike.re_to_complex,
    Complex.exp_ofReal_mul_I_re] using (integral_re hi).symm

theorem abs_fieldCosine_le_one (μ : FieldLaw) (f : RealTest) : |fieldCosine μ f| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_fieldCharacteristic_le_one μ f)

theorem continuous_fieldCosine (f : RealTest) : Continuous (fun μ => fieldCosine μ f) :=
  Complex.continuous_re.comp (continuous_fieldCharacteristic f)

theorem continuous_fieldCosine_test (μ : FieldLaw) : Continuous (fieldCosine μ) :=
  Complex.continuous_re.comp (continuous_fieldCharacteristic_test μ)

variable {ν : CriticalState} {p q : NormalizationTest} {a b : ℕ → ℝ} {μ η : FieldLaw}

/-- Spin flip makes the Ising characteristic functional real at every test. -/
theorem fieldCosine_eq_characteristic (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f : RealTest) : (fieldCosine μ f : ℂ) = fieldCharacteristic μ f := by
  apply Complex.conj_eq_iff_re.mp
  refine congrFun (Continuous.ext_on SchwartzMap.dense_hasCompactSupport
    (Complex.continuous_conj.comp (continuous_fieldCharacteristic_test μ))
    (continuous_fieldCharacteristic_test μ) ?_) f
  intro g hg
  change conj (fieldCharacteristic μ g) = fieldCharacteristic μ g
  rw [← (fieldCharacteristic_hasSum hμ hg).tsum_eq, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  simp only [map_div₀, map_mul, Complex.conj_ofReal, map_pow, Complex.conj_I, map_natCast]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_pow]
  · have hz : (∫ ω : TemperedField, (ω g) ^ n ∂μ.toMeasure) = 0 := by
      simpa only [mixedMoment, Fin.prod_const] using mixedMoment_eq_zero_of_odd hμ hn (fun _ => g)
    simp [hz]

/-- For one window all Fourier parameters are obtained
by testing its nonnegative multiples and using complex conjugation. -/
theorem marginal_eq_of_nonneg_cosine
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hη : IsSubsequentialScalingLimit ν q b η)
    (f : RealTest) (h : ∀ t : ℝ, 0 ≤ t → fieldCosine μ (t • f) = fieldCosine η (t • f)) :
    μ.toMeasure.map (fun ω => ω f) = η.toMeasure.map (fun ω => ω f) := by
  apply Measure.ext_of_charFun
  have hp (t : ℝ) (ht : 0 ≤ t) :
      charFun (μ.toMeasure.map (fun ω => ω f)) t = charFun (η.toMeasure.map (fun ω => ω f)) t := by
    rw [← fieldCharacteristic_smul, ← fieldCharacteristic_smul,
      ← fieldCosine_eq_characteristic hμ, ← fieldCosine_eq_characteristic hη, h t ht]
  funext t
  rcases le_total 0 t with ht | ht
  · exact hp t ht
  · simpa only [← charFun_neg, neg_neg] using congrArg (starRingEnd ℂ) (hp (-t) (neg_nonneg.mpr ht))

/-- A separating family of bounded continuous real observables on the set
of subsequential limits, using only smooth nonnegative compact tests. -/
theorem law_eq_of_nonneg_compact_cosine
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hη : IsSubsequentialScalingLimit ν q b η)
    (h : ∀ f : RealTest, HasCompactSupport (⇑f) → (∀ x, 0 ≤ f x) →
      fieldCosine μ f = fieldCosine η f) :
    μ = η := by
  apply law_eq_of_nonneg_compact_even_moments hμ hη
  intro f hf hpos n
  have he := marginal_eq_of_nonneg_cosine hμ hη f (fun t ht =>
    h _ (hf.smul_left (f := fun _ => t)) (fun x => mul_nonneg ht (hpos x)))
  have hi := congrArg (fun ρ : Measure ℝ => ∫ x, x ^ (2 * n) ∂ρ) he
  have hm : Measurable (fun ω : TemperedField => ω f) := (continuous_eval_const f).measurable
  have hp : Measurable (fun x : ℝ => x ^ (2 * n)) := by fun_prop
  simpa only [integral_map hm.aemeasurable hp.aestronglyMeasurable] using hi

end UniqueCFT
end
