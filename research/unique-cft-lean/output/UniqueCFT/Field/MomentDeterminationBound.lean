module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed

/-! A Gaussian pairing bound on the even moments implies exponential integrability.
The estimates here concern arbitrary real random variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
  {X : Ω → ℝ} {V : ℝ}

/-- The Gaussian bound obtained by summing the pairings of `2n` labels.
The variance parameter can come from a separate majorant. -/
def HasWickMomentBound (ρ : Measure Ω) (X : Ω → ℝ) (V : ℝ) : Prop :=
  ∀ n : ℕ, (∫ ω, X ω ^ (2 * n) ∂ρ) ≤
    ((2 * n).factorial : ℝ) / (2 ^ n * (n.factorial : ℝ)) * V ^ n

/-- Cancellation of the exponential-series factorial leaves a summable bound. -/
theorem HasWickMomentBound.coefficient_le (h : HasWickMomentBound ρ X V) (n : ℕ) :
    (∫ ω, X ω ^ (2 * n) ∂ρ) / ((2 * n).factorial : ℝ) ≤ (V / 2) ^ n / (n.factorial : ℝ) := by
  refine (div_le_div_of_nonneg_right (h n) (by positivity)).trans_eq ?_
  rw [div_pow]
  field_simp

/-- Integrate the even exponential series with no growth requirement on odd moments. -/
theorem HasWickMomentBound.hasSum_cosh (h : HasWickMomentBound ρ X V)
    (hint : ∀ n : ℕ, Integrable (fun ω => X ω ^ (2 * n)) ρ) :
    HasSum (fun n : ℕ => (∫ ω, X ω ^ (2 * n) ∂ρ) / ((2 * n).factorial : ℝ))
      (∫ ω, Real.cosh (X ω) ∂ρ) := by
  let F := fun (n : ℕ) (ω : Ω) => X ω ^ (2 * n) / ((2 * n).factorial : ℝ)
  have hi (n : ℕ) : Integrable (F n) ρ := (hint n).div_const _
  have hs : Summable (fun n => ∫ ω, ‖F n ω‖ ∂ρ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) (Real.summable_pow_div_factorial (V / 2))
    have hpos (ω : Ω) : 0 ≤ F n ω :=
      div_nonneg (Even.pow_nonneg (even_two_mul _) _) (by positivity)
    simp_rw [Real.norm_of_nonneg (hpos _)]
    unfold F
    rw [integral_div]
    exact h.coefficient_le n
  have ht := hasSum_integral_of_summable_integral_norm hi hs
  simpa only [F, integral_div, Real.cosh_eq_tsum] using ht

/-- A Gaussian pairing bound controls the expectation of `exp |X|`. -/
theorem HasWickMomentBound.integrable_exp_abs [IsProbabilityMeasure ρ] (h : HasWickMomentBound ρ X V)
    (hm : Measurable X) (hint : ∀ n : ℕ, Integrable (fun ω => X ω ^ (2 * n)) ρ) :
    Integrable (fun ω => Real.exp |X ω|) ρ := by
  have hs := h.hasSum_cosh hint
  have hcosh : Integrable (fun ω => Real.cosh (X ω)) ρ := by
    apply Integrable.of_integral_ne_zero
    rw [← hs.tsum_eq]
    apply ne_of_gt
    refine hs.summable.tsum_pos (fun n => div_nonneg
      (integral_nonneg fun _ => Even.pow_nonneg (even_two_mul _) _) (by positivity)) 0 ?_
    simp
  have hmeas := Real.continuous_exp.measurable.comp (continuous_abs.measurable.comp hm)
  refine (hcosh.const_mul 2).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.cosh_abs, Real.cosh_eq]
  linarith [Real.exp_pos (-|X ω|)]

/-- For a spin-symmetric law the Laplace transform is its even moment series. -/
theorem HasWickMomentBound.hasSum_exp_of_odd [IsProbabilityMeasure ρ]
    (h : HasWickMomentBound ρ X V) (hm : Measurable X)
    (hint : ∀ n : ℕ, Integrable (fun ω => X ω ^ (2 * n)) ρ)
    (hodd : ∀ n : ℕ, (∫ ω, X ω ^ (2 * n + 1) ∂ρ) = 0) :
    HasSum (fun n : ℕ => (∫ ω, X ω ^ (2 * n) ∂ρ) / ((2 * n).factorial : ℝ))
      (∫ ω, Real.exp (X ω) ∂ρ) := by
  let F := fun (n : ℕ) (ω : Ω) => X ω ^ n / (n.factorial : ℝ)
  let B := fun (n : ℕ) (ω : Ω) => |X ω| ^ n / (n.factorial : ℝ)
  have hb (ω : Ω) : HasSum (fun n => B n ω) (Real.exp |X ω|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hs : HasSum (fun n => ∫ ω, F n ω ∂ρ) (∫ ω, Real.exp (X ω) ∂ρ) := by
    apply hasSum_integral_of_dominated_convergence B
    · exact fun n => (show Measurable (F n) by unfold F; fun_prop).aestronglyMeasurable
    · exact fun n => Eventually.of_forall fun ω => le_of_eq (by simp [F, B])
    · exact Eventually.of_forall fun ω => (hb ω).summable
    · exact (h.integrable_exp_abs hm hint).congr (Eventually.of_forall fun ω => (hb ω).tsum_eq.symm)
    · refine Eventually.of_forall fun ω => ?_
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
  have he : HasSum (fun n => ∫ ω, F (2 * n) ω ∂ρ) (∫ ω, Real.cosh (X ω) ∂ρ) := by
    simpa only [F, integral_div] using h.hasSum_cosh hint
  have ho : HasSum (fun n => ∫ ω, F (2 * n + 1) ω ∂ρ) 0 := by
    simp only [F, integral_div, hodd, zero_div, hasSum_zero]
  rw [hs.unique (HasSum.even_add_odd he ho), add_zero]
  exact h.hasSum_cosh hint

/-- The corresponding sharp Gaussian upper estimate on the exponential moment. -/
theorem HasWickMomentBound.integral_exp_le [IsProbabilityMeasure ρ]
    (h : HasWickMomentBound ρ X V) (hm : Measurable X)
    (hint : ∀ n : ℕ, Integrable (fun ω => X ω ^ (2 * n)) ρ)
    (hodd : ∀ n : ℕ, (∫ ω, X ω ^ (2 * n + 1) ∂ρ) = 0) :
    (∫ ω, Real.exp (X ω) ∂ρ) ≤ Real.exp (V / 2) := by
  refine hasSum_le h.coefficient_le (h.hasSum_exp_of_odd hm hint hodd) ?_
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

/-- Absolute exponential integrability permits termwise integration of the
Fourier series of a real random variable at frequency one. -/
theorem hasSum_characteristic_of_integrable_exp_abs (hm : Measurable X)
    (h : Integrable (fun ω => Real.exp |X ω|) ρ) :
    HasSum (fun n : ℕ => Complex.ofReal (∫ ω, X ω ^ n ∂ρ) * Complex.I ^ n / (n.factorial : ℂ))
      (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂ρ) := by
  let F := fun (n : ℕ) (ω : Ω) => ((X ω : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)
  let B := fun (n : ℕ) (ω : Ω) => |X ω| ^ n / (n.factorial : ℝ)
  have hb (ω : Ω) : HasSum (fun n => B n ω) (Real.exp |X ω|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hs : HasSum (fun n => ∫ ω, F n ω ∂ρ) (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂ρ) := by
    apply hasSum_integral_of_dominated_convergence B
    · exact fun n => (show Measurable (F n) by unfold F; fun_prop).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun ω => le_of_eq (by
        simp only [F, B, norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, Complex.norm_natCast])
    · exact Eventually.of_forall fun ω => (hb ω).summable
    · exact h.congr (Eventually.of_forall fun ω => (hb ω).tsum_eq.symm)
    · refine Eventually.of_forall fun ω => ?_
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
  simpa only [F, mul_pow, integral_div, integral_mul_const, ← Complex.ofReal_pow,
    integral_complex_ofReal] using hs

end UniqueCFT
end
