module

public import UniqueCFT.Observation.GaussianBessel
public import UniqueCFT.Observation.SignalGradient

/-! A priori projection bound on the expected posterior covariances of an
endpoint observable. The input can be shifted by an arbitrary fixed signal.
No ferromagnetic comparison is used here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω ι : Type*} [Fintype Ω] [Fintype ι]

namespace Mixture

variable (p : Ω → ℝ) (S : Ω → E) (u w : Ω → ℝ)
  (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)

include hp hp1

theorem continuous_cov : Continuous (cov p S u w) :=
  (contDiff_mean p S (u * w) hp hp1).continuous.sub
    ((contDiff_mean p S u hp hp1).continuous.mul (contDiff_mean p S w hp hp1).continuous)

theorem abs_cov_le_sum (hu : ∀ i, |u i| ≤ 1) (y : E) :
    |cov p S u w y| ≤ 2 * ∑ i, |w i| := by
  have hw : ∀ i, |w i| ≤ ∑ j, |w j| := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
  have huw : ∀ i, |(u * w) i| ≤ ∑ j, |w j| := by
    intro i
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu i)).trans (hw i)
  unfold cov
  refine (abs_sub _ _).trans ?_
  rw [two_mul, abs_mul]
  exact add_le_add (abs_mean_le p S _ hp hp1 huw y)
    ((mul_le_of_le_one_left (abs_nonneg _) (abs_mean_le p S u hp hp1 hu y)).trans
      (abs_mean_le p S w hp hp1 hw y))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_cov_shift (hu : ∀ i, |u i| ≤ 1) (a : E) :
    Integrable (fun y => cov p S u w (y + a)) (stdGaussian E) := by
  have hc : Continuous (fun y => cov p S u w (y + a)) :=
    (continuous_cov p S u w hp hp1).comp (continuous_id.add continuous_const)
  apply Integrable.of_bound hc.aestronglyMeasurable (2 * ∑ i, |w i|)
  exact Filter.Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact abs_cov_le_sum p S u w hp hp1 hu (y + a)

end Mixture

namespace Signal

open Mixture

variable (v : ι → E) (σ : ι → Ω → ℝ) (p u : Ω → ℝ)
  (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hu : ∀ i, |u i| ≤ 1)

include hp hp1 hu

theorem norm_fderiv_mean_le (y : E) :
    ‖fderiv ℝ (mean p (linear v σ) u) y‖ ≤
      ∑ x, (2 * ∑ i, |σ x i|) * ‖v x‖ := by
  rw [fderiv_mean σ p u v hp hp1, innerSL_apply_norm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_cov_le_sum p _ u _ hp hp1 hu y) (norm_nonneg _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For arbitrary directions, the total projected vector has norm at most one. -/
theorem norm_sq_sum_integral_cov_shift_le_one (a : E) :
    ‖∑ x, (∫ y, cov p (linear v σ) u (σ x) (y + a) ∂stdGaussian E) • v x‖ ^ 2 ≤ 1 := by
  let S := linear v σ
  let f := fun y => mean p S u (y + a)
  let V := ∑ x, (∫ y, cov p S u (σ x) (y + a) ∂stdGaussian E) • v x
  have hc : ContDiff ℝ 1 f :=
    (contDiff_mean p S u hp hp1).comp (contDiff_id.add contDiff_const)
  have hb (y : E) : ‖fderiv ℝ f y‖ ≤ ∑ x, (2 * ∑ i, |σ x i|) * ‖v x‖ := by
    unfold f
    rw [fderiv_comp_add_right]
    exact norm_fderiv_mean_le v σ p u hp hp1 hu _
  refine Gaussian.norm_sq_le_one_of_integral_fderiv V f hc
    (fun y => abs_mean_le p S u hp hp1 hu _) hb ?_
  have he (y : E) : fderiv ℝ f y V =
      ∑ x, cov p S u (σ x) (y + a) * ⟪v x, V⟫ := by
    unfold f S
    rw [fderiv_comp_add_right, fderiv_mean σ p u v hp hp1, innerSL_apply_apply, sum_inner]
    simp only [real_inner_smul_left]
  simp only [he]
  rw [integral_finsetSum _ (fun x _ =>
    Integrable.mul_const (integrable_cov_shift p S u (σ x) hp hp1 hu a) ⟪v x, V⟫)]
  simp only [integral_mul_const]
  rw [← real_inner_self_eq_norm_sq]
  exact (sum_inner _ _ V).trans (Finset.sum_congr rfl fun x _ => real_inner_smul_left _ _ _)

variable {v}

/-- Bessel bound for a fixed exterior record and a fixed input signal shift.
Averaging over either of these records can then only decrease the sum of squares. -/
theorem Orthogonal.sum_sq_integral_cov_shift_le_one (hv : Orthogonal v) (a : E) :
    (∑ x, ‖v x‖ ^ 2 * (∫ y, cov p (linear v σ) u (σ x) (y + a) ∂stdGaussian E) ^ 2) ≤ 1 := by
  rw [← hv.norm_sum_sq]
  exact norm_sq_sum_integral_cov_shift_le_one v σ p u hp hp1 hu a

theorem Orthogonal.sum_sq_integral_cov_le_one (hv : Orthogonal v) :
    (∑ x, ‖v x‖ ^ 2 * (∫ y, cov p (linear v σ) u (σ x) y ∂stdGaussian E) ^ 2) ≤ 1 := by
  simpa only [add_zero] using hv.sum_sq_integral_cov_shift_le_one σ p u hp hp1 hu 0

end Signal
end UniqueCFT.Observation
end
