module

public import StressTensor.Affine.Norm.Moment
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The amplified squared density distance divided by the squared
step size converges to the positive series of differentiated tensor
norms. The finite-model bound is used only for this interchange. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open Filter MeasureTheory UniqueCFT.Observation.Mixture
open ProbabilityTheory (stdGaussian)
open scoped Topology

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

def coefficient (n : ℕ) (f : (Fin n → I) → ℝ) : ℝ :=
  3 ^ n * (∑ t, f t ^ 2) / n.factorial

theorem coefficient_nonneg (n : ℕ) (f : (Fin n → I) → ℝ) : 0 ≤ coefficient n f := by
  unfold coefficient
  positivity

theorem norm_coefficient_le {R : ℝ} (n : ℕ) (f : (Fin n → I) → ℝ)
    (h : ∀ t, |f t| ≤ R ^ n) :
    ‖coefficient n f‖ ≤ (3 * Fintype.card I * R ^ 2) ^ n / n.factorial := by
  rw [Real.norm_of_nonneg (coefficient_nonneg _ _), coefficient]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun t _ => sq_le_sq.mpr
    ((h t).trans (le_abs_self _)))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow] at hb
  refine (mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 3 ^ n by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, mul_assoc]

variable (p : Ω → ℝ) (S V : Ω → EuclideanSpace ℝ I)

def tensorSlope (a : ℝ) (n : ℕ) (t : Fin n → I) : ℝ :=
  (tensor p (S + a • V) n t - tensor p S n t) / a

def energy : ℝ := ∑' n, coefficient n (tangentMoment p S V n)

theorem coefficient_tendsto (n : ℕ) :
    Tendsto (fun a : ℝ => coefficient n (tensorSlope p S V a n))
      (𝓝[≠] 0) (𝓝 (coefficient n (tangentMoment p S V n))) :=
  (tendsto_const_nhds.mul (tendsto_finsetSum _ fun t _ =>
    (tensor_slope_tendsto p S V n t).pow 2)).div_const _

theorem amplified_series (a : ℝ) :
    (∫ y, ((density p (fun i => Real.sqrt 3 • (S + a • V) i) y -
      density p (fun i => Real.sqrt 3 • S i) y) / a) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ I)) =
    ∑' n, coefficient n (tensorSlope p S V a n) := by
  simp_rw [div_pow]
  rw [integral_div, integral_density_sub_sq_eq_tsum _ _ _ _ (EuclideanSpace.basisFun I ℝ),
    ← tsum_div_const]
  refine tsum_congr fun n => ?_
  simp only [momentDistanceSq, tensor_amplified, ← mul_sub, mul_pow, ← Finset.mul_sum,
    coefficient, tensorSlope, div_pow, ← Finset.sum_div]
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem energy_limit (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    Tendsto (fun a : ℝ => ∫ y, ((density p (fun i => Real.sqrt 3 • (S + a • V) i) y -
      density p (fun i => Real.sqrt 3 • S i) y) / a) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ I)) (𝓝[≠] 0) (𝓝 (energy p S V)) := by
  simp_rw [amplified_series]
  obtain ⟨R, _, hR⟩ := tensor_slope_bound p S V hp h1
  refine tendsto_tsum_of_dominated_convergence
    (NormedSpace.expSeries_div_hasSum_exp (3 * Fintype.card I * R ^ 2)).summable
    (coefficient_tendsto p S V) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds
    (0 : ℝ) one_pos)] with a ha
  exact fun n => norm_coefficient_le n _ (hR a
    (by simpa [Metric.mem_closedBall, Real.dist_eq] using ha) n)

end StressTensor.Affine.Norm
end
