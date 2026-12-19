module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A single auxiliary standard normal turns a linear exponential into a
quadratic exponential. The cost of integrating its small quadratic
tilt is bounded by an exponential linear in the tilt. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open ProbabilityTheory MeasureTheory Filter

/-- Uniform control of a small Gaussian square tilt, with cost one at zero. -/
theorem gaussian_small :
    ∃ ε A : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ε →
      Integrable (fun x : ℝ => Real.exp (r * x ^ 2)) (gaussianReal 0 1) ∧
      (∫ x : ℝ, Real.exp (r * x ^ 2) ∂gaussianReal 0 1) ≤ Real.exp (r * A) := by
  obtain ⟨ε, hε, hi⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  simp only [Real.norm_eq_abs, sq_abs] at hi
  refine ⟨ε, (∫ x : ℝ, Real.exp (ε * x ^ 2) ∂gaussianReal 0 1) / ε, hε, ?_⟩
  intro r hr hrε
  have h₁ : 0 ≤ r / ε := div_nonneg hr hε.le
  have h₂ : 0 ≤ 1 - r / ε := sub_nonneg.mpr ((div_le_one hε).mpr hrε)
  have hle (x : ℝ) : Real.exp (r * x ^ 2) ≤ r / ε * Real.exp (ε * x ^ 2) + 1 := by
    have hc := convexOn_exp.2 (Set.mem_univ (ε * x ^ 2)) (Set.mem_univ 0) h₁ h₂
      (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
    rw [show r / ε * (ε * x ^ 2) = r * x ^ 2 by field_simp] at hc
    linarith only [hc, h₁]
  have hm := (hi.const_mul (r / ε)).add (integrable_const (1 : ℝ))
  have hi' : Integrable (fun x : ℝ => Real.exp (r * x ^ 2)) (gaussianReal 0 1) := by
    apply hm.mono' (by fun_prop)
    exact .of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle x
  refine ⟨hi', (integral_mono hi' hm hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul, div_mul_eq_mul_div, ← mul_div_assoc]
  exact Real.add_one_le_exp _

/-- Recover an exponential of a square by integrating a single normal variable. -/
theorem gaussian_linear {q : ℝ} (hq : 0 ≤ q) (b x : ℝ) :
    (∫ g : ℝ, Real.exp (b + Real.sqrt (2 * q) * g * x) ∂gaussianReal 0 1) =
      Real.exp (b + q * x ^ 2) := by
  have he (g : ℝ) : Real.exp (b + Real.sqrt (2 * q) * g * x) =
      Real.exp b * Real.exp ((Real.sqrt (2 * q) * x) * g) := by
    rw [Real.exp_add, mul_right_comm]
  simp only [he, integral_const_mul]
  change Real.exp b * mgf (fun g => g) (gaussianReal 0 1) (Real.sqrt (2 * q) * x) = _
  rw [mgf_fun_id_gaussianReal, Real.exp_add b]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * q)]
  ring_nf

end StressTensor.IsingIII.Score
end
