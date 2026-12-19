module

public import StressTensor.IsingIII.Score.Gaussian.Scalar
import Mathlib.MeasureTheory.Integral.Prod

/-! Inserting one quadratic term into an exponential. Integrability of the
joint function follows from the linear estimate at each normal parameter
and the integrability of the normal square tilt. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open ProbabilityTheory MeasureTheory Filter

/-- A one-dimensional Gaussian integration step. The function `b` may
already contain other squares and a linear combination of the remaining
coordinates. It need not be independent of `X`. -/
theorem gaussian_step {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {b X : Ω → ℝ} (hb : Measurable b) (hX : Measurable X)
    {q J r D : ℝ} (hq : 0 ≤ q) (hJ : 0 ≤ J)
    (hi : Integrable (fun g : ℝ => Real.exp (r * g ^ 2)) (gaussianReal 0 1))
    (hD : (∫ g : ℝ, Real.exp (r * g ^ 2) ∂gaussianReal 0 1) ≤ D)
    (h : ∀ g : ℝ,
      Integrable (fun ω => Real.exp (b ω + Real.sqrt (2 * q) * g * X ω)) μ ∧
      (∫ ω, Real.exp (b ω + Real.sqrt (2 * q) * g * X ω) ∂μ) ≤ J * Real.exp (r * g ^ 2)) :
    Integrable (fun ω => Real.exp (b ω + q * X ω ^ 2)) μ ∧
      (∫ ω, Real.exp (b ω + q * X ω ^ 2) ∂μ) ≤ J * D := by
  let F (z : ℝ × Ω) := Real.exp (b z.2 + Real.sqrt (2 * q) * z.1 * X z.2)
  have hF : AEStronglyMeasurable F ((gaussianReal 0 1).prod μ) := by
    have hm : Measurable F :=
      ((hb.comp measurable_snd).add ((measurable_const.mul measurable_fst).mul
        (hX.comp measurable_snd))).exp
    exact hm.aestronglyMeasurable
  have hi' : Integrable (fun g => ∫ ω, F (g, ω) ∂μ) (gaussianReal 0 1) := by
    apply (hi.const_mul J).mono' hF.integral_prod_right'
    refine .of_forall fun g => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))]
    exact (h g).2
  have hf : Integrable F ((gaussianReal 0 1).prod μ) := by
    refine (integrable_prod_iff hF).mpr ⟨.of_forall fun g => (h g).1, ?_⟩
    simpa only [F, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hi'
  have he (ω : Ω) :
      (∫ g, F (g, ω) ∂gaussianReal 0 1) = Real.exp (b ω + q * X ω ^ 2) :=
    gaussian_linear hq (b ω) (X ω)
  simp_rw [← he]
  refine ⟨hf.integral_prod_right, ?_⟩
  rw [← integral_prod_symm F hf, integral_prod F hf]
  refine (integral_mono hi' (hi.const_mul J) fun g => (h g).2).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hD hJ

end StressTensor.IsingIII.Score
end
