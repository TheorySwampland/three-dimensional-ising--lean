module

public import UniqueCFT.Observation.InverseMoment
public import UniqueCFT.Observation.ConcentrationWeighted
import Mathlib.Tactic.Ring

/-!
Two-sided moments from coordinate estimates on the log-density gradient.
The sum of the squared signal norms is the total weight. The smallness test
multiplies this total weight by a single squared coordinate gradient.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gaussian

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Filter

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {K p : ℝ}

/-- Exponent applied to each squared coordinate after Jensen's inequality. -/
def squareScale (p : ℝ) (w : ι → ℝ) : ℝ := π ^ 2 / 8 * p ^ 2 * ∑ i, w i

theorem squareScale_nonneg (p : ℝ) (hw : ∀ i, 0 ≤ w i) : 0 ≤ squareScale p w :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hw i)

/-- Maximum allowed product of total weight and squared gradient. -/
def gradientThreshold (p : ℝ) : ℝ := 8 / (π ^ 4 * p ^ 2)

theorem gradientThreshold_pos (hp : 1 ≤ p) : 0 < gradientThreshold p := by
  have : 0 < p := zero_lt_one.trans_le hp
  unfold gradientThreshold
  positivity

theorem squareScale_small {L : ℝ} (hp : 1 ≤ p)
    (hsmall : (∑ i, w i) * L ≤ gradientThreshold p) :
    squareScale p w * π ^ 2 * L ≤ 1 := by
  have : 0 < p := zero_lt_one.trans_le hp
  rw [gradientThreshold, le_div_iff₀ (by positivity)] at hsmall
  unfold squareScale
  linear_combination hsmall / 8

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {u : E → ℝ} {m : ι → E → ℝ}

/-- The first rotation step only uses a square exponential estimate for
each coordinate under the reference measure. -/
theorem moments_of_squareExpBound (hu : IsDensity (stdGaussian E) u)
    (hf : ContDiff ℝ 1 (log ∘ u)) (hp : 1 ≤ p) (hw : ∀ i, 0 ≤ w i) (hK : 1 ≤ K)
    (hm : ∀ i, SquareExpBound (stdGaussian E) (m i) (squareScale p w) K)
    (hscore : ∀ x, ‖fderiv ℝ (log ∘ u) x‖ ^ 2 ≤ ∑ i, w i * m i x ^ 2) :
    RpowBound (stdGaussian E) u p K ∧ RpowBound (stdGaussian E) u (-p) K := by
  have hle (x : E) : energy p (log ∘ u) x ≤ exp (π ^ 2 / 8 * p ^ 2 * ∑ i, w i * m i x ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hscore x) (by positivity))
  obtain ⟨hi, he⟩ := weighted_square_exp hw hK hm (continuous_energy p hf).aestronglyMeasurable
    (Eventually.of_forall fun x => (energy_pos _ _ x).le) (Eventually.of_forall hle)
  obtain ⟨h1, h2⟩ := moments_energy hu hf hp hi
  exact ⟨h1.mono he, h2.mono he⟩

/-- Pure noise estimate. Uniformity in dimension follows from the small
product of total signal weight and squared coordinate gradient. -/
theorem moments_of_gradients (hu : IsDensity (stdGaussian E) u)
    (hf : ContDiff ℝ 1 (log ∘ u)) (hp : 1 ≤ p) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, ContDiff ℝ 1 (m i)) (hi : ∀ i, Integrable (m i) (stdGaussian E))
    (hz : ∀ i, (∫ x, m i x ∂stdGaussian E) = 0)
    (hscore : ∀ x, ‖fderiv ℝ (log ∘ u) x‖ ^ 2 ≤ ∑ i, w i * m i x ^ 2)
    (hsmall : ∀ i x, (∑ j, w j) * ‖fderiv ℝ (m i) x‖ ^ 2 ≤ gradientThreshold p) :
    RpowBound (stdGaussian E) u p (√2) ∧ RpowBound (stdGaussian E) u (-p) (√2) := by
  refine moments_of_squareExpBound hu hf hp hw ?_ ?_ hscore
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact fun i => squareExpBound_of_gradient (hm i) (hi i) (hz i) (squareScale_nonneg p hw)
      (fun x => squareScale_small hp (hsmall i x))

section External

variable {B : Type*} [MeasurableSpace B] {ν : Measure B} [IsProbabilityMeasure ν]
    {U : B → E → ℝ} {M : ι → B × E → ℝ}

/-- Only averaged single-coordinate estimates are needed in the conditional
case. Different coordinates may use different local reference observations. -/
theorem moments_local_of_squareExpBound
    (hm : AEMeasurable (Function.uncurry U) (ν.prod (stdGaussian E)))
    (hu : ∀ᵐ b ∂ν, IsDensity (stdGaussian E) (U b))
    (hf : ∀ᵐ b ∂ν, ContDiff ℝ 1 (log ∘ U b)) (hp : 1 ≤ p) (hw : ∀ i, 0 ≤ w i)
    (hK : 1 ≤ K) (hM : ∀ i, SquareExpBound (ν.prod (stdGaussian E)) (M i) (squareScale p w) K)
    (he : AEStronglyMeasurable (localEnergy p U) (ν.prod (stdGaussian E)))
    (hscore : ∀ᵐ z ∂ν.prod (stdGaussian E),
      ‖fderiv ℝ (log ∘ U z.1) z.2‖ ^ 2 ≤ ∑ i, w i * M i z ^ 2) :
    RpowBound (ν.prod (stdGaussian E)) (Function.uncurry U) p K ∧
    RpowBound (ν.prod (stdGaussian E)) (Function.uncurry U) (-p) K := by
  have hle : ∀ᵐ z ∂ν.prod (stdGaussian E), localEnergy p U z ≤
      exp (π ^ 2 / 8 * p ^ 2 * ∑ i, w i * M i z ^ 2) := by
    filter_upwards [hscore] with z hz
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz (by positivity))
  obtain ⟨hi, h1⟩ := weighted_square_exp hw hK hM he
    (Eventually.of_forall fun z => (energy_pos _ _ z.2).le) hle
  obtain ⟨h2, h3⟩ := moments_localEnergy hm hu hf hp hi
  exact ⟨h2.mono h1, h3.mono h1⟩

end External

end UniqueCFT.Observation.Gaussian
end
