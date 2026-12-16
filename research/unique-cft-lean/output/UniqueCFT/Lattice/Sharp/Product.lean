module

public import UniqueCFT.Lattice.Sharp.Projection

/-!
# Stability of the product of two posterior predictions

The two signed likelihoods and the unsigned likelihood enter with the
same unit Lipschitz bound. No reciprocal moment or lower bound on an
individual value of the likelihood is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open MeasureTheory ProbabilityTheory
open UniqueCFT.Observation Mixture
open scoped RealInnerProductSpace

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p u v : Ω → ℝ} {S T : Ω → E} {K : ℝ}

/-- The product of the two posterior means against the true report
density, with one of the two normalizing factors canceled. -/
def posteriorProduct (p : Ω → ℝ) (S : Ω → E) (u v : Ω → ℝ) (y : E) :=
  density (p * u) S y * density (p * v) S y / density p S y

variable (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
include hp h1

theorem posteriorProduct_eq (S : Ω → E) (u v : Ω → ℝ) (y : E) :
    posteriorProduct p S u v y =
      density p S y * Mixture.mean p S u y * Mixture.mean p S v y := by
  rw [posteriorProduct, ← Transfer.weighted_mean hp h1 S u, ← Transfer.weighted_mean hp h1 S v]
  have hn := (density_pos p S hp h1 y).ne'
  field_simp

theorem weighted_covariance (S : Ω → E) (u v : Ω → ℝ) (y : E) :
    density (p * (u * v)) S y - posteriorProduct p S u v y =
      density p S y * Mixture.cov p S u v y := by
  rw [posteriorProduct_eq hp h1, ← Transfer.weighted_mean hp h1 S (u * v), Mixture.cov]
  ring

include hu hv

theorem posteriorProduct_sub_le (S T : Ω → E) (y : E) :
    |posteriorProduct p S u v y - posteriorProduct p T u v y| ≤
      |density (p * u) S y - density (p * u) T y| +
      |density (p * v) S y - density (p * v) T y| +
      |density p S y - density p T y| := by
  have ha := Mixture.abs_mean_le p T u hp h1 hu y
  have hb := Mixture.abs_mean_le p S v hp h1 hv y
  have he : posteriorProduct p S u v y - posteriorProduct p T u v y =
      (density (p * u) S y - density (p * u) T y) * Mixture.mean p S v y +
      (density (p * v) S y - density (p * v) T y) * Mixture.mean p T u y -
      (density p S y - density p T y) * (Mixture.mean p S v y * Mixture.mean p T u y) := by
    rw [posteriorProduct_eq hp h1, posteriorProduct_eq hp h1,
      ← Transfer.weighted_mean hp h1 S u, ← Transfer.weighted_mean hp h1 T u,
      ← Transfer.weighted_mean hp h1 S v, ← Transfer.weighted_mean hp h1 T v]
    ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ha
  · rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) ha).trans hb)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_posteriorProduct (S : Ω → E) :
    Integrable (posteriorProduct p S u v) (stdGaussian E) := by
  have hm : Measurable (posteriorProduct p S u v) :=
    ((continuous_density _ _).measurable.mul (continuous_density _ _).measurable).div
      (continuous_density _ _).measurable
  refine (integrable_density p S).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [posteriorProduct_eq hp h1, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos
    (density_pos p S hp h1 y)]
  exact (mul_le_of_le_one_right (mul_nonneg (density_pos p S hp h1 y).le (abs_nonneg _))
    (Mixture.abs_mean_le p S v hp h1 hv y)).trans
    (mul_le_of_le_one_right (density_pos p S hp h1 y).le (Mixture.abs_mean_le p S u hp h1 hu y))

theorem posteriorProduct_projection (ht : Projects S T)
    (hK : RpowBound (stdGaussian E) (density p (fun i => Real.sqrt 2 • S i)) 2 K) :
    |(∫ y, posteriorProduct p S u v y ∂stdGaussian E) -
      ∫ y, posteriorProduct p T u v y ∂stdGaussian E| ≤
      3 * Real.sqrt (2 * Real.sqrt (overlapError p S T) * Real.sqrt K) := by
  have hu' := integrable_posteriorProduct hp h1 hu hv S
  have hv' := integrable_posteriorProduct hp h1 hu hv T
  have hi (q : Ω → ℝ) := ((integrable_density q S).sub (integrable_density q T)).abs
  rw [← integral_sub hu' hv']
  refine abs_integral_le_integral_abs.trans ((integral_mono (hu'.sub hv').abs
    (((hi (p * u)).add (hi (p * v))).add (hi p))
    (posteriorProduct_sub_le hp h1 hu hv S T)).trans ?_)
  rw [integral_add' ((hi (p * u)).add (hi (p * v))) (hi p),
    integral_add' (hi (p * u)) (hi (p * v))]
  have he := likelihood_projection hp (u := 1) (fun _ => by simp) ht hK
  rw [mul_one] at he
  exact (add_le_add (add_le_add (likelihood_projection hp hu ht hK)
    (likelihood_projection hp hv ht hK)) he).trans_eq (by ring)

end UniqueCFT.Sharp

end
