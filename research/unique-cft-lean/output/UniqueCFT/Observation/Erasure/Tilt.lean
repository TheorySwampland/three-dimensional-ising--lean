module

public import UniqueCFT.Observation.Erasure.Replica
import Mathlib.Tactic.Ring

/-!
The exponential-overlap moments needed for erasure follow from a second
moment on each amplified signal. Negating one signal does not change its
second moment, so both signs are available without additional data.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure.Experiment

open MeasureTheory Real Filter UniqueCFT.Observation

open Mixture ProbabilityTheory
open scoped RealInnerProductSpace

variable {B Ω Ω' E : Type*} [MeasurableSpace B] [Fintype Ω] [Fintype Ω']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Experiment B Ω Ω' E)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ρ : Measure B} [IsProbabilityMeasure ρ]


variable {K p s t : ℝ}

private theorem square_density_neg (q : B → Ω' → ℝ) (T : Ω' → E)
    (mq : ∀ j, Measurable (fun b => q b j))
    (hq : ∀ b j, 0 ≤ q b j) (sq₁ : ∀ b, ∑ j, q b j = 1)
    (h : RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity q T) 2 K) :
    RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity q (-T)) 2 K := by
  have hi := integrable_conditionalDensity_sq ρ q (-T) mq hq sq₁
  refine ⟨by simpa only [Real.rpow_two] using hi, ?_⟩
  refine le_trans (le_of_eq ?_) h.integral_le
  simp only [Real.rpow_two, sq]
  rw [integral_conditionalDensity_mul ρ q q (-T) (-T) mq hq sq₁ mq hq sq₁,
    integral_conditionalDensity_mul ρ q q T T mq hq sq₁ mq hq sq₁]
  simp only [overlap, Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg]

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']

/-- Raising the tilt to an arbitrary product of two real scales corresponds
to multiplying the conditional likelihoods with the scaled signals. -/
theorem tilt_moment_eq (s t : ℝ) :
    (∫ z, A.tilt z ^ (s * t) ∂A.law ρ) =
      ∫ z, conditionalDensity A.P (fun i => s • A.S i) z *
        conditionalDensity A.Q (fun j => t • A.T j) z ∂ρ.prod (stdGaussian E) := by
  rw [integral_conditionalDensity_mul_smul ρ A.P A.Q A.S A.T A.mP A.hP A.sP
    A.mQ A.hQ A.sQ s t]
  have h := A.integral_test (ρ := ρ) (fun i j => exp (s * t * ⟪A.S i, A.T j⟫))
  simp only [erased, pairMean] at h
  refine Eq.trans ?_ h
  simp only [tilt, mul_comm (s * t), Real.exp_mul]

theorem tilt_rpowBound
    (hS : RpowBound (ρ.prod (stdGaussian E))
      (conditionalDensity A.P (fun i => s • A.S i)) 2 K)
    (hT : RpowBound (ρ.prod (stdGaussian E))
      (conditionalDensity A.Q (fun j => t • A.T j)) 2 K) :
    RpowBound (A.law ρ) A.tilt (s * t) K := by
  refine ⟨A.integrable_test (fun i j => exp ⟪A.S i, A.T j⟫ ^ (s * t)), ?_⟩
  rw [A.tilt_moment_eq]
  have hP := (isDensity_conditionalDensity ρ A.P (fun i => s • A.S i)
    A.mP A.hP A.sP).positive.mono fun _ h => h.le
  have hQ := (isDensity_conditionalDensity ρ A.Q (fun j => t • A.T j)
    A.mQ A.hQ A.sQ).positive.mono fun _ h => h.le
  exact (Bound.mul_of_square
    (by simpa only [Real.rpow_two] using Bound.of_rpow hS hP)
    (by simpa only [Real.rpow_two] using Bound.of_rpow hT hQ) hP hQ).integral_le

/-- Two second-moment assumptions yield all overlap-tilt moments with
orders between `-2p` and `2p`. -/
theorem tilt_moments (hp : 0 ≤ p)
    (hS : RpowBound (ρ.prod (stdGaussian E))
      (conditionalDensity A.P (fun i => √(2 * p) • A.S i)) 2 K)
    (hT : RpowBound (ρ.prod (stdGaussian E))
      (conditionalDensity A.Q (fun j => √(2 * p) • A.T j)) 2 K) :
    Moments (A.law ρ) A.tilt (2 * p) (1 + K) := by
  have hT' : RpowBound (ρ.prod (stdGaussian E))
      (conditionalDensity A.Q (fun j => (-√(2 * p)) • A.T j)) 2 K := by
    simpa only [Pi.neg_def, neg_smul] using
      square_density_neg A.Q _ A.mQ A.hQ A.sQ hT
  have hpos := A.tilt_rpowBound hS hT
  have hneg := A.tilt_rpowBound hS hT'
  rw [Real.mul_self_sqrt (by positivity)] at hpos
  rw [mul_neg, Real.mul_self_sqrt (by positivity)] at hneg
  exact Moments.of_bounds
    (A.integrable_test (fun i j => exp ⟪A.S i, A.T j⟫)).aemeasurable
    (Eventually.of_forall A.tilt_pos) hpos hneg

end UniqueCFT.Erasure.Experiment
end
