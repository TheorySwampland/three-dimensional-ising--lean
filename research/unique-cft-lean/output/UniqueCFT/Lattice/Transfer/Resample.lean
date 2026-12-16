module

public import UniqueCFT.Lattice.Transfer.Smoothing
public import UniqueCFT.Lattice.Sharp.Product
import Mathlib.Tactic.Ring

/-! The noisy replacement of one bounded test is a contraction. The exact
two-endpoint prediction is the pairing of this replacement with the other
test in the original spin law. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory ProbabilityTheory Observation Gaussian Filter

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype X]

def resample (p : X → ℝ) (S : X → E) (z : E) (f : X → ℝ) : ℝ :=
  ∫ y, kernel z y * Mixture.mean p S f y ∂stdGaussian E

variable {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (S : X → E) {f g : X → ℝ}

include hp h1

theorem resample_integrable (z : E) (hf : ∀ i, |f i| ≤ 1) :
    Integrable (fun y => kernel z y * Mixture.mean p S f y) (stdGaussian E) :=
  shifted_integrable z (Mixture.contDiff_mean p S f hp h1).continuous.measurable
    (Mixture.abs_mean_le p S f hp h1 hf)

theorem resample_bound (z : E) (hf : ∀ i, |f i| ≤ 1) : |resample p S z f| ≤ 1 := by
  unfold resample
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_kernel z]
  refine integral_mono (resample_integrable hp h1 S z hf).abs (integrable_kernel z) ?_
  intro y
  change |kernel z y * Mixture.mean p S f y| ≤ _
  rw [abs_mul, abs_of_pos (kernel_pos _ _)]
  exact mul_le_of_le_one_right (kernel_pos _ _).le (Mixture.abs_mean_le p S f hp h1 hf y)

theorem resample_shift (x z : E) (hf : ∀ i, |f i| ≤ 1) :
    |resample p S x f - resample p S z f| ≤ shiftDistance x z :=
  shifted_difference x z (Mixture.contDiff_mean p S f hp h1).continuous.measurable
    (Mixture.abs_mean_le p S f hp h1 hf)

theorem resample_contract (z : E) (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    {δ : ℝ} (hfg : ∀ i, |f i - g i| ≤ δ) :
    |resample p S z f - resample p S z g| ≤ δ := by
  have hu := resample_integrable hp h1 S z hf
  have hv := resample_integrable hp h1 S z hg
  rw [resample, resample, ← integral_sub hu hv]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ y, kernel z y * δ ∂stdGaussian E := by
      refine integral_mono (hu.sub hv).abs ((integrable_kernel _).mul_const _) ?_
      intro y
      have he : Mixture.mean p S f y - Mixture.mean p S g y =
          Mixture.mean p S (f - g) y := by
        simp only [Mixture.mean, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      change |kernel z y * Mixture.mean p S f y - kernel z y * Mixture.mean p S g y| ≤ _
      rw [← mul_sub, he, abs_mul, abs_of_pos (kernel_pos _ _)]
      exact mul_le_mul_of_nonneg_left (Mixture.abs_mean_le p S _ hp h1 hfg y) (kernel_pos _ _).le
    _ = δ := by rw [integral_mul_const, integral_kernel, one_mul]

theorem resample_pair (hf : ∀ i, |f i| ≤ 1) (g : X → ℝ) :
    (∑ i, p i * resample p S (S i) f * g i) =
      ∫ y, Sharp.posteriorProduct p S f g y ∂stdGaussian E := by
  have h (i : X) : Integrable (fun y => p i * (kernel (S i) y * Mixture.mean p S f y) * g i)
      (stdGaussian E) := ((resample_integrable hp h1 S (S i) hf).const_mul _).mul_const _
  simp only [resample, ← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _ fun i _ => h i]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  rw [Sharp.posteriorProduct_eq hp h1, mul_assoc, mul_left_comm, weighted_mean hp h1]
  simp only [Mixture.density, Pi.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end UniqueCFT.Transfer
end
