module

public import UniqueCFT.Observation.Mixture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Posterior probabilities, expectations and covariances after a finite
Gaussian observation. No measurable structure is needed for these pointwise
identities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open Gaussian
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type*} [Fintype Ω]

/-- The posterior mass at a single configuration. -/
def posterior (p : Ω → ℝ) (S : Ω → E) (y : E) (i : Ω) : ℝ :=
  p i * kernel (S i) y / density p S y

/-- Conditional mean under the finite posterior. -/
def mean (p : Ω → ℝ) (S : Ω → E) (u : Ω → ℝ) (y : E) : ℝ :=
  ∑ i, posterior p S y i * u i

/-- Conditional covariance under the finite posterior. -/
def cov (p : Ω → ℝ) (S : Ω → E) (u v : Ω → ℝ) (y : E) : ℝ :=
  mean p S (u * v) y - mean p S u y * mean p S v y

variable (p : Ω → ℝ) (S : Ω → E) (u v : Ω → ℝ)

theorem posterior_nonneg (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (y : E) (i : Ω) :
    0 ≤ posterior p S y i :=
  div_nonneg (mul_nonneg (hp i) (kernel_pos _ _).le) (density_pos p S hp h1 y).le

theorem sum_posterior (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (y : E) :
    ∑ i, posterior p S y i = 1 := by
  unfold posterior
  rw [← Finset.sum_div]
  exact div_self (density_pos p S hp h1 y).ne'

theorem posterior_mul_density (y : E) (hy : density p S y ≠ 0) (i : Ω) :
    posterior p S y i * density p S y = p i * kernel (S i) y :=
  div_mul_cancel₀ _ hy

theorem mean_eq_div : mean p S u = density (p * u) S / density p S := by
  funext y
  change _ = (∑ i, p i * u i * kernel (S i) y) / density p S y
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold posterior
  ring

theorem abs_mean_le {B : ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hu : ∀ i, |u i| ≤ B) (y : E) : |mean p S u y| ≤ B := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i, posterior p S y i * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := posterior_nonneg p S hp h1 y i
      rw [abs_mul, abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_left (hu i) h
    _ = _ := by rw [← Finset.sum_mul, sum_posterior p S hp h1, one_mul]

theorem cov_comm (y : E) : cov p S u v y = cov p S v u y := by
  rw [cov, cov, mul_comm u v, mul_comm (mean p S u y)]

theorem contDiff_density : ContDiff ℝ 1 (density p S) := by
  change ContDiff ℝ 1 fun y => ∑ i, p i * Real.exp ((innerSL ℝ (S i)) y - ‖S i‖ ^ 2 / 2)
  fun_prop

theorem contDiff_log_density (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    ContDiff ℝ 1 (Real.log ∘ density p S) :=
  (contDiff_density p S).log (fun y => (density_pos p S hp h1 y).ne')

theorem contDiff_mean (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    ContDiff ℝ 1 (mean p S u) := by
  rw [mean_eq_div]
  exact (contDiff_density _ _).div (contDiff_density _ _)
    (fun y => (density_pos p S hp h1 y).ne')

theorem hasFDerivAt_density (y : E) :
    HasFDerivAt (density p S)
      (∑ i, p i • kernel (S i) y • innerSL ℝ (S i)) y := by
  unfold density
  refine HasFDerivAt.fun_sum fun i _ => ?_
  exact (((innerSL ℝ (S i)).hasFDerivAt.sub_const (‖S i‖ ^ 2 / 2)).exp).const_mul (p i)

/-- The score of the density is the posterior mean signal. -/
theorem hasFDerivAt_log_density (y : E) (hy : density p S y ≠ 0) :
    HasFDerivAt (Real.log ∘ density p S)
      (innerSL ℝ (∑ i, posterior p S y i • S i)) y := by
  refine ((hasFDerivAt_density p S y).log hy).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  simp only [smul_apply, sum_apply,
    innerSL_apply_apply, sum_inner, real_inner_smul_left, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold posterior
  ring

/-- The gradient of a posterior mean is its posterior covariance with the signal. -/
theorem hasFDerivAt_mean (y : E) (hy : density p S y ≠ 0) :
    HasFDerivAt (mean p S u)
      (innerSL ℝ (∑ i, (posterior p S y i * (u i - mean p S u y)) • S i)) y := by
  have hd := (hasDerivAt_inv hy).comp_hasFDerivAt y (hasFDerivAt_density p S y)
  have hf : mean p S u = fun z => density (p * u) S z * (density p S z)⁻¹ := by
    rw [mean_eq_div]
    exact funext fun z => div_eq_mul_inv _ _
  rw [hf]
  refine ((hasFDerivAt_density (p * u) S y).fun_mul hd).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  simp only [add_apply, smul_apply,
    sum_apply, innerSL_apply_apply, sum_inner, real_inner_smul_left,
    smul_eq_mul, Pi.mul_apply, Function.comp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold posterior
  field_simp
  ring

end UniqueCFT.Observation.Mixture
end
