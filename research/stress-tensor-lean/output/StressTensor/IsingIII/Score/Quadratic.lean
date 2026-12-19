module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-! Finite sums of magnetic pair tests enter through their covariance
matrix. A centered representative only sees the centered sum, so the
quadratic estimate involves its variance even when the means are large. -/

@[expose] public section
namespace StressTensor.IsingIII.Score

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ}

private theorem covariance_cs {U V : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    covariance U V μ ^ 2 ≤ variance U μ * variance V μ := by
  have hd : discrim (variance U μ) (2 * covariance U V μ) (variance V μ) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have h := variance_nonneg (t • U + V) μ
    rw [variance_add (hU.const_smul t) hV, variance_smul, covariance_smul_left] at h
    linarith only [h]
  unfold discrim at hd
  linarith only [hd]

private theorem family_variance (X : Fin m → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) (α : ℝ) :
    variance (α • ∑ i, X i) μ =
      ∑ i, ∑ j, α ^ 2 * ((∫ ω, X i ω * X j ω ∂μ) -
        (∫ ω, X i ω ∂μ) * (∫ ω, X j ω ∂μ)) := by
  rw [variance_smul, variance_sum hX]
  simp only [Finset.mul_sum, covariance_eq_sub (hX _) (hX _), Pi.mul_apply]

/-- Positivity of the quadratic form, without restrictions on correlations. -/
theorem family_nonneg (X : Fin m → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) (α : ℝ) :
    0 ≤ ∑ i, ∑ j, α ^ 2 * ((∫ ω, X i ω * X j ω ∂μ) -
      (∫ ω, X i ω ∂μ) * (∫ ω, X j ω ∂μ)) := by
  rw [← family_variance μ X hX α]
  exact variance_nonneg _ _

/-- The response of a finite family against a centered variable is
controlled by its second moment and the sum of pairwise covariances. -/
theorem family_cs (Y : Ω → ℝ) (hY : MemLp Y 2 μ) (h0 : (∫ ω, Y ω ∂μ) = 0)
    (X : Fin m → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) (α : ℝ) :
    (∑ i, α * (∫ ω, Y ω * X i ω ∂μ)) ^ 2 ≤
      (∫ ω, Y ω ^ 2 ∂μ) * (∑ i, ∑ j, α ^ 2 * ((∫ ω, X i ω * X j ω ∂μ) -
        (∫ ω, X i ω ∂μ) * (∫ ω, X j ω ∂μ))) := by
  have hs : MemLp (∑ i, X i) 2 μ := memLp_finsetSum' _ fun i _ => hX i
  have hc := covariance_cs μ hY (hs.const_smul α)
  rw [variance_of_integral_eq_zero hY.aemeasurable h0, family_variance μ X hX α,
    covariance_smul_right, covariance_sum_right hX hY] at hc
  simpa only [Finset.mul_sum, covariance_eq_sub hY (hX _), Pi.mul_apply, h0,
    zero_mul, sub_zero] using hc

end StressTensor.IsingIII.Score
