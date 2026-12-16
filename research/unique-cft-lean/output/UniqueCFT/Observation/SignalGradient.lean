module

public import UniqueCFT.Observation.Signal
public import UniqueCFT.Observation.MixturePosterior
import Mathlib.Tactic.Ring

/-! The posterior score and the derivative of a posterior mean in site
coordinates. Orthogonality turns their squared norms into dose-weighted sums. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open Mixture
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω ι : Type*} [Fintype ι] [Fintype Ω]
  {v : ι → E} (σ : ι → Ω → ℝ) (p u : Ω → ℝ)

/-- Exchange configurations and sites in a weighted signal sum. -/
theorem sum_linear (v : ι → E) (a : Ω → ℝ) :
    ∑ i, a i • linear v σ i = ∑ x, (∑ i, a i * σ x i) • v x := by
  simp only [linear, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem fderiv_log_density (v : ι → E) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (y : E) :
    fderiv ℝ (Real.log ∘ density p (linear v σ)) y =
      innerSL ℝ (∑ x, mean p (linear v σ) (σ x) y • v x) := by
  have hy := (density_pos p (linear v σ) hp h1 y).ne'
  rw [(hasFDerivAt_log_density p _ y hy).fderiv, sum_linear]
  rfl

theorem fderiv_mean (v : ι → E) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (y : E) :
    fderiv ℝ (mean p (linear v σ) u) y =
      innerSL ℝ (∑ x, cov p (linear v σ) u (σ x) y • v x) := by
  have hy := (density_pos p (linear v σ) hp h1 y).ne'
  rw [(hasFDerivAt_mean p _ u y hy).fderiv, sum_linear]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold cov
  let S := linear v σ
  change (∑ i, posterior p S y i * (u i - mean p S u y) * σ x i) =
    (∑ i, posterior p S y i * (u i * σ x i)) -
      mean p S u y * (∑ i, posterior p S y i * σ x i)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Orthogonal.norm_fderiv_log_density_sq (hv : Orthogonal v)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (y : E) :
    ‖fderiv ℝ (Real.log ∘ density p (linear v σ)) y‖ ^ 2 =
      ∑ x, ‖v x‖ ^ 2 * mean p (linear v σ) (σ x) y ^ 2 := by
  rw [fderiv_log_density σ p v hp h1, innerSL_apply_norm, hv.norm_sum_sq]

theorem Orthogonal.norm_fderiv_mean_sq (hv : Orthogonal v)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (y : E) :
    ‖fderiv ℝ (mean p (linear v σ) u) y‖ ^ 2 =
      ∑ x, ‖v x‖ ^ 2 * cov p (linear v σ) u (σ x) y ^ 2 := by
  rw [fderiv_mean σ p u v hp h1, innerSL_apply_norm, hv.norm_sum_sq]

/-- A comparison bound on each real-field covariance gives an immediate
pointwise bound on the gradient, independent of the posterior field. -/
theorem Orthogonal.norm_fderiv_mean_sq_le (hv : Orthogonal v)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (y : E) (G : ι → ℝ)
    (hc : ∀ x, |cov p (linear v σ) u (σ x) y| ≤ G x) :
    ‖fderiv ℝ (mean p (linear v σ) u) y‖ ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 * G x ^ 2 := by
  rw [hv.norm_fderiv_mean_sq σ p u hp h1 y]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hc x).trans (le_abs_self _))) (sq_nonneg _)

end UniqueCFT.Observation.Signal
end
