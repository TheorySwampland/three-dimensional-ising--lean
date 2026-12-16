module

public import UniqueCFT.Observation.InverseMomentWeighted
public import UniqueCFT.Observation.MixtureSymmetry
public import UniqueCFT.Observation.SignalGradient

/-!
Finite orthogonal observations of a spin-flip symmetric prior. The only model
input to the pure noise estimate is an all-real-field covariance comparison
and an explicit weighted smallness condition. The conditional version, which
does not assume symmetry, is reduced to local posterior-mean estimates.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open MeasureTheory ProbabilityTheory Mixture Gaussian Real Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω ι : Type*} [Fintype ι] [Fintype Ω]
  {v : ι → E} (σ : ι → Ω → ℝ)

section Symmetric

variable (q : Ω → ℝ)

/-- A single odd statistic, even if it has no observation coordinate of
its own, has a Gaussian square exponential moment under the covariance test. -/
theorem Orthogonal.squareExpBound_of_covariance (u : Ω → ℝ)
    (hv : Orthogonal v) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1)
    (e : Ω ≃ Ω) (he : ∀ i, q (e i) = q i) (hσ : ∀ x i, σ x (e i) = -σ x i)
    (hu : ∀ i, u (e i) = -u i) (G : ι → ℝ)
    (hc : ∀ y x, |cov q (linear v σ) u (σ x) y| ≤ G x)
    {a : ℝ} (ha : 0 ≤ a)
    (hsmall : a * π ^ 2 * (∑ i, ‖v i‖ ^ 2 * G i ^ 2) ≤ 1) :
    SquareExpBound (stdGaussian E) (mean q (linear v σ) u) a (√2) := by
  apply squareExpBound_of_gradient
    (contDiff_mean q _ u hq h1) (integrable_mean q _ u hq h1)
    (integral_mean_zero q _ u hq h1 e he (linear_flip v σ e hσ) hu) ha
  intro y
  exact (mul_le_mul_of_nonneg_left
    (hv.norm_fderiv_mean_sq_le σ q u hq h1 y G (hc y)) (by positivity)).trans hsmall

/-- Uniform positive and inverse moments under pure noise. All scale factors
can be included in the vectors `v`. The covariance majorant need not be
symmetric, and zero signal directions are allowed. -/
theorem Orthogonal.moments_of_covariance (hv : Orthogonal v)
    (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1)
    (e : Ω ≃ Ω) (he : ∀ i, q (e i) = q i) (hσ : ∀ x i, σ x (e i) = -σ x i)
    (G : ι → ι → ℝ)
    (hc : ∀ y i j, |cov q (linear v σ) (σ i) (σ j) y| ≤ G i j)
    {p : ℝ} (hp : 1 ≤ p)
    (hsmall : ∀ i, (∑ k, ‖v k‖ ^ 2) * (∑ j, ‖v j‖ ^ 2 * G i j ^ 2) ≤
      gradientThreshold p) :
    RpowBound (stdGaussian E) (density q (linear v σ)) p (√2) ∧
    RpowBound (stdGaussian E) (density q (linear v σ)) (-p) (√2) := by
  refine moments_of_squareExpBound (isDensity q _ hq h1)
    (contDiff_log_density q _ hq h1) hp (w := fun j => ‖v j‖ ^ 2)
    (m := fun i => mean q (linear v σ) (σ i)) (fun _ => sq_nonneg _) ?_ ?_ ?_
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact fun i => hv.squareExpBound_of_covariance σ q (σ i) hq h1 e he hσ (hσ i) (G i)
      (fun y => hc y i) (squareScale_nonneg p (fun _ => sq_nonneg _))
      (squareScale_small hp (hsmall i))
  · exact fun y => (hv.norm_fderiv_log_density_sq σ q hq h1 y).le

end Symmetric

section External

variable {B : Type*} [MeasurableSpace B] {ν : Measure B} [IsProbabilityMeasure ν]
  {Q : B → Ω → ℝ} {p K : ℝ}

omit [FiniteDimensional ℝ E] in
/-- Joint measurability when the prior is selected by the external observation. -/
theorem measurable_local_density (S : Ω → E) (hQ : ∀ i, Measurable (fun b => Q b i)) :
    Measurable (fun z : B × E => density (Q z.1) S z.2) := by
  unfold density
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((hQ i).comp measurable_fst).mul ((continuous_kernel _).measurable.comp measurable_snd)

omit [FiniteDimensional ℝ E] in
theorem measurable_local_mean (S : Ω → E) (u : Ω → ℝ)
    (hQ : ∀ i, Measurable (fun b => Q b i)) :
    Measurable (fun z : B × E => mean (Q z.1) S u z.2) := by
  simp only [mean_eq_div, Pi.div_apply]
  exact (measurable_local_density S (Q := fun b => Q b * u)
    (fun i => (hQ i).mul_const _)).div (measurable_local_density S hQ)

/-- With an external observation, it suffices to control one posterior mean at
a time under the product of the external law with independent pure noise. -/
theorem Orthogonal.moments_of_local_mean (hv : Orthogonal v)
    (hQ : ∀ i, Measurable (fun b => Q b i))
    (hq : ∀ b i, 0 ≤ Q b i) (h1 : ∀ b, ∑ i, Q b i = 1)
    (hp : 1 ≤ p) (hK : 1 ≤ K)
    (hm : ∀ i, SquareExpBound (ν.prod (stdGaussian E))
      (fun z => mean (Q z.1) (linear v σ) (σ i) z.2)
      (squareScale p (fun j => ‖v j‖ ^ 2)) K) :
    RpowBound (ν.prod (stdGaussian E)) (fun z => density (Q z.1) (linear v σ) z.2) p K ∧
    RpowBound (ν.prod (stdGaussian E)) (fun z => density (Q z.1) (linear v σ) z.2) (-p) K := by
  let S := linear v σ
  have hd (z : B × E) : ‖fderiv ℝ (log ∘ density (Q z.1) S) z.2‖ ^ 2 =
      ∑ i, ‖v i‖ ^ 2 * mean (Q z.1) S (σ i) z.2 ^ 2 :=
    hv.norm_fderiv_log_density_sq σ (Q z.1) (hq z.1) (h1 z.1) z.2
  refine moments_local_of_squareExpBound (U := fun b => density (Q b) S)
    (M := fun i z => mean (Q z.1) S (σ i) z.2)
    (w := fun i => ‖v i‖ ^ 2)
    (measurable_local_density S hQ).aemeasurable
    (Eventually.of_forall fun b => isDensity (Q b) S (hq b) (h1 b))
    (Eventually.of_forall fun b => contDiff_log_density (Q b) S (hq b) (h1 b))
    hp (fun _ => sq_nonneg _) hK hm ?_ (Eventually.of_forall fun z => (hd z).le)
  unfold localEnergy energy
  simp only [hd]
  exact (Measurable.exp (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((measurable_local_mean S (σ i) hQ).pow_const 2)))).aestronglyMeasurable

end External

end UniqueCFT.Observation.Signal
end
