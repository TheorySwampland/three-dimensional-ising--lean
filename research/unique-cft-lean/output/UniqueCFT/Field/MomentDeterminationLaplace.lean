module

public import UniqueCFT.Field.MomentDeterminationPositive
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Recovery of the field law from compact nonnegative sources.
Along each source ray, Laplace data on any set accumulating at zero suffice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

/-- The Laplace functional on real test functions. -/
def fieldLaplace (μ : FieldLaw) (f : RealTest) : ℝ :=
  ∫ ω : TemperedField, Real.exp (ω f) ∂μ.toMeasure

theorem fieldLaplace_smul (μ : FieldLaw) (f : RealTest) (t : ℝ) :
    fieldLaplace μ (t • f) = mgf (fun ω => ω f) μ.toMeasure t := by
  simp only [fieldLaplace, mgf, map_smul, smul_eq_mul]

variable {ν : CriticalState} {p q : NormalizationTest} {a b : ℕ → ℝ} {μ η : FieldLaw}

/-- All real exponential tilts of a compact test have finite expectation. -/
theorem integrableExpSet_test (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    integrableExpSet (fun ω => ω f) μ.toMeasure = Set.univ := by
  refine Set.eq_univ_of_forall fun t => ?_
  have hc : HasCompactSupport (⇑(t • f)) := hf.smul_left (f := fun _ => t)
  have hm : Continuous (fun ω : TemperedField => Real.exp (t * ω f)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_eval_const f))
  refine (integrable_exp_abs_test hμ hc).mono' hm.measurable.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, map_smul, smul_eq_mul]
  exact Real.exp_le_exp.mpr (le_abs_self _)

/-- The Laplace functional is real analytic on every compact test ray. -/
theorem analyticOnNhd_fieldLaplace_smul (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    AnalyticOnNhd ℝ (fun t : ℝ => fieldLaplace μ (t • f)) Set.univ := by
  simp_rw [fieldLaplace_smul]
  simpa only [integrableExpSet_test hμ hf, interior_univ] using
    (analyticOnNhd_mgf (X := fun ω : TemperedField => ω f) (μ := μ.toMeasure))

/-- Taylor coefficients recover the moments of the given smearing. -/
theorem iteratedDeriv_fieldLaplace_zero (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : RealTest} (hf : HasCompactSupport (⇑f)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => fieldLaplace μ (t • f)) 0 =
      ∫ ω : TemperedField, (ω f) ^ n ∂μ.toMeasure := by
  simp_rw [fieldLaplace_smul]
  exact iteratedDeriv_mgf_zero (X := fun ω : TemperedField => ω f) (μ := μ.toMeasure)
    (by rw [integrableExpSet_test hμ hf, interior_univ]; exact Set.mem_univ _) n

/-- Along each positive ray it is enough to have equal Laplace values at
arbitrarily small positive parameters. The parameters can vary with the test. -/
theorem law_eq_of_nonneg_compact_laplace_frequently
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hη : IsSubsequentialScalingLimit ν q b η)
    (h : ∀ f : RealTest, HasCompactSupport (⇑f) → (∀ x, 0 ≤ f x) →
      ∃ᶠ t : ℝ in 𝓝[>] 0, fieldLaplace μ (t • f) = fieldLaplace η (t • f)) :
    μ = η := by
  apply law_eq_of_nonneg_compact_even_moments hμ hη
  intro f hf hpos n
  have he := (analyticOnNhd_fieldLaplace_smul hμ hf).eq_of_frequently_eq
    (analyticOnNhd_fieldLaplace_smul hη hf) ((h f hf hpos).filter_mono (nhdsGT_le_nhdsNE _))
  rw [← iteratedDeriv_fieldLaplace_zero hμ hf, ← iteratedDeriv_fieldLaplace_zero hη hf, he]

/-- The nonnegative compact Laplace functional determines every Ising weak limit. -/
theorem law_eq_of_nonneg_compact_laplace
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hη : IsSubsequentialScalingLimit ν q b η)
    (h : ∀ f : RealTest, HasCompactSupport (⇑f) → (∀ x, 0 ≤ f x) →
      fieldLaplace μ f = fieldLaplace η f) :
    μ = η := by
  apply law_eq_of_nonneg_compact_laplace_frequently hμ hη
  intro f hf hpos
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h _ (hf.smul_left (f := fun _ => t)) (fun x => mul_nonneg (le_of_lt ht) (hpos x))

end UniqueCFT
end
