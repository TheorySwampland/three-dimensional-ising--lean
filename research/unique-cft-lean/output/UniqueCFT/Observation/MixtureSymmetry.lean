module

public import UniqueCFT.Observation.MixturePosterior
public import UniqueCFT.Observation.Signal
import Mathlib.Tactic.Linarith

/-! Spin-flip symmetry gives centered posterior means under pure noise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type*}

theorem Signal.linear_flip {ι : Type*} [Fintype ι] (v : ι → E) (σ : ι → Ω → ℝ)
    (e : Ω ≃ Ω) (hσ : ∀ x i, σ x (e i) = -σ x i) (i : Ω) :
    Signal.linear v σ (e i) = -Signal.linear v σ i := by
  simp only [Signal.linear, hσ, neg_smul, Finset.sum_neg_distrib]

theorem Gaussian.kernel_neg_neg (v y : E) : kernel (-v) (-y) = kernel v y := by
  simp only [kernel, inner_neg_left, inner_neg_right, neg_neg, norm_neg]

namespace Mixture

variable [Fintype Ω] (p : Ω → ℝ) (S : Ω → E) (u : Ω → ℝ)

theorem density_neg (e : Ω ≃ Ω) (he : ∀ i, p (e i) = p i)
    (hS : ∀ i, S (e i) = -S i) (y : E) : density p S (-y) = density p S y := by
  unfold density
  rw [← e.sum_comp (fun i => p i * kernel (S i) (-y))]
  simp only [he, hS, kernel_neg_neg]

theorem posterior_flip (e : Ω ≃ Ω) (he : ∀ i, p (e i) = p i)
    (hS : ∀ i, S (e i) = -S i) (y : E) (i : Ω) :
    posterior p S (-y) (e i) = posterior p S y i := by
  rw [posterior, he, hS, kernel_neg_neg, density_neg p S e he hS, posterior]

theorem mean_neg (e : Ω ≃ Ω) (he : ∀ i, p (e i) = p i)
    (hS : ∀ i, S (e i) = -S i) (hu : ∀ i, u (e i) = -u i) (y : E) :
    mean p S u (-y) = -mean p S u y := by
  unfold mean
  rw [← e.sum_comp (fun i => posterior p S (-y) i * u i)]
  simp only [posterior_flip p S e he hS, hu, mul_neg, Finset.sum_neg_distrib]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_mean (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    Integrable (mean p S u) (stdGaussian E) := by
  have hu : ∀ i, |u i| ≤ ∑ j, |u j| := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)
  apply Integrable.of_bound (contDiff_mean p S u hp h1).continuous.aestronglyMeasurable
    (∑ j, |u j|)
  exact Filter.Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact abs_mean_le p S u hp h1 hu y

theorem integral_mean_zero (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (e : Ω ≃ Ω) (he : ∀ i, p (e i) = p i)
    (hS : ∀ i, S (e i) = -S i) (hu : ∀ i, u (e i) = -u i) :
    (∫ y, mean p S u y ∂stdGaussian E) = 0 := by
  have h : (∫ y, mean p S u y ∂stdGaussian E) = ∫ y, mean p S u (-y) ∂stdGaussian E := by
    let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    calc
      _ = ∫ y, mean p S u y ∂(stdGaussian E).map L := by rw [stdGaussian_map]
      _ = _ := integral_map L.continuous.aemeasurable
        (contDiff_mean p S u hp h1).continuous.aestronglyMeasurable
  simp only [mean_neg p S u e he hS hu, integral_neg] at h
  linarith

end Mixture
end UniqueCFT.Observation
end
