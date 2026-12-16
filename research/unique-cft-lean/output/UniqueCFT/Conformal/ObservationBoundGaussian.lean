module

public import UniqueCFT.Conformal.ObservationBound
public import UniqueCFT.Observation.Gaussian

/-! A standard Gaussian observation multiplies each cosine expectation
by exactly the same scalar at the two signs of the variation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Observation.Gaussian

/-- A deterministic signal observed in independent standard Gaussian noise.
The formula includes the case of a zero test vector. -/
theorem integral_cos_add_inner (v : E) (a : ℝ) :
    (∫ y, Real.cos (a + ⟪v, y⟫) ∂stdGaussian E) =
      Real.exp (-‖v‖ ^ 2 / 2) * Real.cos a := by
  let Z : E → ℂ := fun y => Complex.exp (((a + ⟪v, y⟫ : ℝ) : ℂ) * Complex.I)
  have hi : Integrable Z (stdGaussian E) :=
    (integrable_const (1 : ℝ)).mono' (by unfold Z; fun_prop)
      (Filter.Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have he : (∫ y, Z y ∂stdGaussian E) =
      Complex.exp ((a : ℂ) * Complex.I) * (Real.exp (-‖v‖ ^ 2 / 2) : ℂ) := by
    unfold Z
    simp_rw [← real_inner_comm v, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [integral_const_mul, ← charFun_apply, charFun_stdGaussian]
    push_cast
    rfl
  have hre := integral_re hi
  rw [he] at hre
  rw [mul_comm (Real.exp _)]
  simpa only [Z, RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hre

/-- Integrating the noise first leaves the characteristic function of the
signal, times the explicit Gaussian factor, for any finite signal measure. -/
theorem integral_prod_cos_add_inner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) (v : E) :
    (∫ p, Real.cos (X p.1 + ⟪v, p.2⟫) ∂P.prod (stdGaussian E)) =
      Real.exp (-‖v‖ ^ 2 / 2) * ∫ ω, Real.cos (X ω) ∂P := by
  have hi : Integrable (fun p : Ω × E => Real.cos (X p.1 + ⟪v, p.2⟫))
      (P.prod (stdGaussian E)) :=
    (integrable_const (1 : ℝ)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [integral_prod _ hi]
  simp_rw [integral_cos_add_inner, integral_const_mul]

end Observation.Gaussian

/-- The vector v specifies the projection of the noise on the test
space. It is independent of the sign of the deformation. -/
def noisyFieldCosine (μ : FieldLaw) (f : RealTest) (v : E) : ℝ :=
  ∫ p : TemperedField × E, Real.cos (p.1 f + ⟪v, p.2⟫)
    ∂μ.toMeasure.prod (stdGaussian E)

theorem noisyFieldCosine_eq (μ : FieldLaw) (f : RealTest) (v : E) :
    noisyFieldCosine μ f v = Real.exp (-‖v‖ ^ 2 / 2) * fieldCosine μ f := by
  rw [fieldCosine_eq_integral]
  exact Observation.Gaussian.integral_prod_cos_add_inner
    (P := μ.toMeasure) (X := fun ω => ω f) (continuous_eval_const f).measurable v

/-- The exact common factor in the observed symmetric quotient. -/
theorem noisyFieldCosine_variation (μ : FieldLaw) (f : RealTest) (Δ h N V : ℝ)
    (v : E) (hv : ‖v‖ ^ 2 = N ^ (2 * Δ - 3) * V) :
    (noisyFieldCosine μ (timePullback Δ f h) v -
      noisyFieldCosine μ (timePullback Δ f (-h)) v) / (2 * h) =
      observationAttenuation Δ V N * cosineVariation Δ μ f h := by
  rw [noisyFieldCosine_eq, noisyFieldCosine_eq, hv, ← mul_sub, mul_div_assoc]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Scaling a unit observation test by the inverse signal strength gives
the required variance, with no assumption that the test is nonzero. -/
theorem observation_noise_norm_sq {N : ℝ} (hN : 0 < N) (Δ : ℝ) (v : E) :
    ‖(N ^ (3/2 - Δ))⁻¹ • v‖ ^ 2 = N ^ (2 * Δ - 3) * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Real.rpow_neg hN.le,
    ← Real.rpow_mul_natCast hN.le]
  rw [Nat.cast_ofNat]
  rw [show -(3/2 - Δ) * 2 = 2 * Δ - 3 by ring]

/-- The variance in the observed quotient is the squared norm of the
original test, before scaling by the inverse signal strength. -/
theorem noisyFieldCosine_scaled_variation (μ : FieldLaw) (f : RealTest)
    (Δ h : ℝ) {N : ℝ} (hN : 0 < N) (v : E) :
    (noisyFieldCosine μ (timePullback Δ f h) ((N ^ (3/2 - Δ))⁻¹ • v) -
      noisyFieldCosine μ (timePullback Δ f (-h)) ((N ^ (3/2 - Δ))⁻¹ • v)) / (2 * h) =
      observationAttenuation Δ (‖v‖ ^ 2) N * cosineVariation Δ μ f h :=
  noisyFieldCosine_variation μ f Δ h N _ _ (observation_noise_norm_sq hN Δ v)

end UniqueCFT
end
