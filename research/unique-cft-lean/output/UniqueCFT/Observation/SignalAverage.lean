module

public import UniqueCFT.Observation.SignalBessel

/-! Averaging the projection bound over external observations and true
signals. The prior and the shift may depend on one another arbitrarily. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Mixture

variable (p : X → Ω → ℝ) (S : Ω → E) (u w : Ω → ℝ) (Y : X → E)
  (mp : ∀ i, Measurable fun x => p x i) (mY : Measurable Y)
include mp mY

theorem measurable_mean_param : Measurable (fun x => mean (p x) S u (Y x)) := by
  have mk (i : Ω) : Measurable fun x => Gaussian.kernel (S i) (Y x) :=
    (Gaussian.continuous_kernel (S i)).measurable.comp mY
  have md : Measurable (fun x => density (p x) S (Y x)) :=
    Finset.measurable_fun_sum _ fun i _ => (mp i).mul (mk i)
  exact Finset.measurable_fun_sum _ fun i _ =>
    (((mp i).mul (mk i)).div md).mul measurable_const

theorem measurable_cov_param : Measurable (fun x => cov (p x) S u w (Y x)) :=
  (measurable_mean_param p S (u * w) Y mp mY).sub
    ((measurable_mean_param p S u Y mp mY).mul (measurable_mean_param p S w Y mp mY))

end Mixture

namespace Signal

open Mixture

variable (ρ : Measure X) [IsProbabilityMeasure ρ]

/-- Averaging contracts every nonnegative weighted sum of squares. -/
theorem sum_sq_integral_le (w : ι → ℝ) (H : ι → X → ℝ) {K : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hH : ∀ i, MemLp (H i) 2 ρ)
    (hK : ∀ᵐ x ∂ρ, ∑ i, w i * H i x ^ 2 ≤ K) :
    (∑ i, w i * (∫ x, H i x ∂ρ) ^ 2) ≤ K := by
  have hi (i : ι) : Integrable (fun x => w i * H i x ^ 2) ρ :=
    (hH i).integrable_sq.const_mul _
  calc
    _ ≤ ∑ i, w i * ∫ x, H i x ^ 2 ∂ρ := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      have h := variance_nonneg (H i) ρ
      rw [variance_eq_sub (hH i)] at h
      exact sub_nonneg.mp h
    _ = ∫ x, ∑ i, w i * H i x ^ 2 ∂ρ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      simp only [integral_const_mul]
    _ ≤ ∫ _x, K ∂ρ :=
      integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const _) hK
    _ = K := integral_eq_const (Filter.Eventually.of_forall fun _ => rfl)

variable [FiniteDimensional ℝ E] {v : ι → E} (σ : ι → Ω → ℝ) (p : X → Ω → ℝ)
  (u : Ω → ℝ) (a : X → E)
  (mp : ∀ i, Measurable fun x => p x i) (hp : ∀ x i, 0 ≤ p x i)
  (hp1 : ∀ x, ∑ i, p x i = 1) (hu : ∀ i, |u i| ≤ 1) (ma : Measurable a)

include mp hp hp1 hu ma

/-- The measured covariance after averaging over both the exterior record
and the independent interior noise is integrable. -/
theorem integrable_cov_average (v : ι → E) (i : ι) :
    Integrable (fun z : X × E => cov (p z.1) (linear v σ) u (σ i) (z.2 + a z.1))
      (ρ.prod (stdGaussian E)) := by
  have hm : Measurable (fun z : X × E => cov (p z.1) (linear v σ) u (σ i) (z.2 + a z.1)) :=
    measurable_cov_param (fun z : X × E => p z.1) _ _ _ _
      (fun j => (mp j).comp measurable_fst) (measurable_snd.add (ma.comp measurable_fst))
  refine Integrable.of_bound hm.aestronglyMeasurable (2 * ∑ j, |σ i j|) ?_
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]
    exact abs_cov_le_sum _ _ _ _ (hp z.1) (hp1 z.1) hu _

/-- The covariance estimate for the full, possibly mismatched, input law.
The outside variable may contain all input spins and all exterior noise. -/
theorem Orthogonal.sum_sq_integral_cov_average_le_one (hv : Orthogonal v) :
    (∑ i, ‖v i‖ ^ 2 * (∫ z : X × E, cov (p z.1) (linear v σ) u (σ i) (z.2 + a z.1)
      ∂ρ.prod (stdGaussian E)) ^ 2) ≤ 1 := by
  let H := fun i x => ∫ y, cov (p x) (linear v σ) u (σ i) (y + a x) ∂stdGaussian E
  have hi := integrable_cov_average ρ σ p u a mp hp hp1 hu ma v
  have hH (i : ι) : MemLp (H i) 2 ρ := by
    refine MemLp.of_bound (hi i).aestronglyMeasurable.integral_prod_right'
      (2 * ∑ j, |σ i j|) (Filter.Eventually.of_forall fun x => ?_)
    have hbound : ∀ᵐ y ∂stdGaussian E,
        ‖cov (p x) (linear v σ) u (σ i) (y + a x)‖ ≤ 2 * ∑ j, |σ i j| :=
      Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact abs_cov_le_sum _ _ _ _ (hp x) (hp1 x) hu _
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbound
  have he (i : ι) :
      (∫ z : X × E, cov (p z.1) (linear v σ) u (σ i) (z.2 + a z.1)
        ∂ρ.prod (stdGaussian E)) = ∫ x, H i x ∂ρ := integral_prod _ (hi i)
  simp only [he]
  exact sum_sq_integral_le ρ (fun i => ‖v i‖ ^ 2) H (fun _ => sq_nonneg _) hH
    (Filter.Eventually.of_forall fun x =>
      hv.sum_sq_integral_cov_shift_le_one σ (p x) u (hp x) (hp1 x) hu (a x))

end Signal
end UniqueCFT.Observation
end
