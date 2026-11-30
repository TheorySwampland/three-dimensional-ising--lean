module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second moments and quadratic weights for the insertion spectral measure. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NonzeroQFT

private theorem re_charFun_eq_integral_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x, Real.cos (t * x) ∂μ := by
  rw [charFun_apply_real, ← RCLike.re_eq_complex_re, ← integral_re]
  · simp only [RCLike.re_eq_complex_re, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    simp only [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, le_rfl]

private theorem cos_diff_quotient_tendsto (x : ℝ) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ n, u n ≠ 0) :
    Tendsto (fun n => (1 - Real.cos (u n * x)) / u n ^ 2) atTop (𝓝 (x ^ 2 / 2)) := by
  by_cases hx : x = 0
  · simp [hx]
  have h₀ : Tendsto (fun n => u n * x / 2) atTop (𝓝 0) := by
    simpa using (hu.mul_const x).div_const 2
  have h₁ : Tendsto (fun n => u n * x / 2) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀, .of_forall fun n => by simp [hp n, hx]⟩
  have h₂ := ((Real.tendsto_sin_div_nhdsNE_zero.comp h₁).pow 2).mul_const (x ^ 2 / 2)
  simp only [one_pow, one_mul] at h₂
  refine h₂.congr fun n => ?_
  change (Real.sin (u n * x / 2) / (u n * x / 2)) ^ 2 * (x ^ 2 / 2) = _
  rw [div_pow, Real.sin_sq_eq_half_sub]
  rw [show 2 * (u n * x / 2) = u n * x by ring]
  field_simp [hp n, hx]

private theorem real_charFun_diff_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ContDiff ℝ 2 (charFun μ)) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), (charFun μ 0).re - (charFun μ t).re ≤ C * t ^ 2 := by
  let f : ℝ → ℝ := fun t => (charFun μ t).re
  have hf : ContDiff ℝ 2 f := Complex.reCLM.contDiff.comp h
  have heven : (fun t => f (-t)) = f := by ext t; simp [f]
  have hzero : deriv f 0 = 0 := by
    have hneg : deriv (fun t => f (-t)) 0 = -deriv f 0 := by simp [deriv_comp_neg]
    rw [heven] at hneg
    linarith
  have htaylor (t : ℝ) :
      taylorWithinEval f 2 univ 0 t = f 0 + (iteratedDeriv 2 f 0 / 2) * t ^ 2 := by
    rw [show (2 : ℕ) = (1 + 1) by rfl, taylorWithinEval_succ, taylorWithinEval_succ]
    simp [iteratedDerivWithin_univ, iteratedDeriv_one, hzero, smul_eq_mul]
    ring
  let a := iteratedDeriv 2 f 0 / 2
  refine ⟨1 + |a|, ?_⟩
  have hb := (taylor_isLittleO_univ (x₀ := 0) hf).bound (c := 1) one_pos
  filter_upwards [hb] with t ht
  rw [htaylor, sub_zero, one_mul, Real.norm_of_nonneg (sq_nonneg t)] at ht
  change f 0 - f t ≤ (1 + |a|) * t ^ 2
  have hr := (neg_le_abs (f t - (f 0 + a * t ^ 2))).trans ht
  have ha := mul_le_mul_of_nonneg_right (neg_le_abs a) (sq_nonneg t)
  linarith

/-- Twice continuously differentiable characteristic functions have a finite second moment. -/
theorem insertionSpectrum_integrable_sq_of_contDiff_charFun {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ContDiff ℝ 2 (charFun μ)) : Integrable (fun x : ℝ => x ^ 2) μ := by
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let G : ℕ → ℝ → ℝ := fun n x => (1 - Real.cos (u n * x)) / (u n) ^ 2
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hup (n : ℕ) : 0 < u n := by dsimp [u]; positivity
  have hGf : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (x ^ 2 / 2)) :=
    ae_of_all _ fun x => cos_diff_quotient_tendsto x hu fun n => (hup n).ne'
  have hGnn (n : ℕ) (x : ℝ) : 0 ≤ G n x :=
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
  have hcos (t : ℝ) : Integrable (fun x => Real.cos (t * x)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    exact Real.abs_cos_le_one _
  have hGint (n : ℕ) : Integrable (G n) μ := ((integrable_const (1 : ℝ)).sub (hcos (u n))).div_const _
  obtain ⟨C, hC⟩ := real_charFun_diff_bound h
  have hGB : ∀ᶠ n in atTop, ∫ x, G n x ∂μ ≤ C := by
    filter_upwards [hu.eventually hC] with n hn
    have heq : (∫ x, (1 - Real.cos (u n * x)) ∂μ) =
        (charFun μ 0).re - (charFun μ (u n)).re := by
      rw [integral_sub (integrable_const (1 : ℝ)) (hcos (u n)),
        re_charFun_eq_integral_cos, re_charFun_eq_integral_cos]
      simp
    change (∫ x, (1 - Real.cos (u n * x)) / (u n) ^ 2 ∂μ) ≤ C
    rw [integral_div, heq]
    exact (div_le_iff₀ (sq_pos_of_pos (hup n))).2 hn
  have hhalf : Integrable (fun x : ℝ => x ^ 2 / 2) μ := by
    refine integrable_of_tendsto hGf (fun n => (hGint n).aestronglyMeasurable) ?_
    refine ne_of_lt ((liminf_le_of_frequently_le' (x := ENNReal.ofReal C) ?_).trans_lt
      ENNReal.ofReal_lt_top)
    refine (hGB.mono fun n hn => ?_).frequently
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hGint n)]
    simp only [Real.norm_of_nonneg (hGnn n _)]
    exact ENNReal.ofReal_le_ofReal hn
  convert hhalf.const_mul 2 using 1
  ext x
  ring

/-- If the negative second derivative of one characteristic function is another
characteristic function, the second measure is the quadratically weighted first measure. -/
theorem insertionSpectrum_measure_eq_withDensity_of_iteratedDeriv {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsmooth : ContDiff ℝ 2 (charFun μ))
    (h : ∀ t : ℝ, iteratedDeriv 2 (charFun μ) t = -charFun ν t) :
    ν = μ.withDensity (fun x : ℝ => (‖(x : ℂ)‖₊ : ℝ≥0∞) ^ 2) := by
  have hint := insertionSpectrum_integrable_sq_of_contDiff_charFun hsmooth
  have hLp : MemLp (id : ℝ → ℝ) 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).2 hint
  let w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ 2)
  have hw (x : ℝ) : w x = (‖(x : ℂ)‖₊ : ℝ≥0∞) ^ 2 := by
    change ENNReal.ofReal (x ^ 2) = ‖(x : ℂ)‖ₑ ^ 2
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]
  have hm : Measurable w := by dsimp [w]; fun_prop
  have ht : ∀ᵐ x ∂μ, w x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hwint := (hasFiniteIntegral_iff_ofReal (ae_of_all μ sq_nonneg)).mp hint.hasFiniteIntegral
  let : IsFiniteMeasure (μ.withDensity w) := isFiniteMeasure_withDensity hwint.ne
  rw [← funext hw]
  apply Measure.ext_of_charFun
  funext t
  have hd := h t
  rw [iteratedDeriv_charFun hLp, Complex.I_sq, neg_one_mul] at hd
  rw [charFun_apply_real (μ := μ.withDensity w), integral_withDensity_eq_integral_toReal_smul hm ht]
  simpa only [Complex.real_smul, w, ENNReal.toReal_ofReal (sq_nonneg _), Complex.ofReal_pow]
    using (neg_inj.mp hd).symm

end NonzeroQFT
end
