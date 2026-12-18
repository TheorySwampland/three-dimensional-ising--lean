module

public import StressTensor.Affine.Replica.Distribution
public import UniqueCFT.Lattice.Sharp.Discarded
import StressTensor.Affine.Move

/-! The covariance of the discarded signal and its replica expression.
Spin reversal proves that the second moments are already centered. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing Translation
open UniqueCFT.Sharp (pairKernel)
open scoped RealInnerProductSpace

variable {D : Finset Site} {κ : Type} [DecidableEq κ]
    (ν : CriticalState) (π : ↥D → κ) (b : Site → ℝ)

def discarded (ω : State D) := signal D b ω - block π (signal D b ω)

/-- Entry of Q Cov(A) Q in the original orthonormal site coordinates. -/
def projectedCovariance :=
  pairKernel (prior ν D) (fun i ω => discarded π b ω i)

def hilbertSchmidt :=
  Real.sqrt (∑ i, ∑ j, projectedCovariance ν π b i j ^ 2)

theorem discarded_mean (i : ↥D) :
    (∑ ω, prior ν D ω * discarded π b ω i) = 0 := by
  let F (σ : SpinConfiguration) := (rawSignal D b σ - block π (rawSignal D b σ)) i
  have hl : SpinLocal D F := by
    intro σ τ h
    simp only [F, signal_reads D b σ τ h]
  have hr := reversal_covariance ν b 0 0 D
  have hodd (σ : SpinConfiguration) : F (fun x => !(σ x)) = -F σ := by
    unfold F
    rw [hr.sig]
    change (-rawSignal D b σ - block π (-rawSignal D b σ)) i = _
    rw [map_neg, neg_sub_neg, ← neg_sub, PiLp.neg_apply]
  have hi := hr.spin hl
  simp only [hodd, integral_neg] at hi
  rw [← integral_state ν D (fun ω => discarded π b ω i)]
  simp only [discarded, signal_read]
  change (∫ σ, F σ ∂ν.val.toMeasure) = 0
  linarith only [hi]

theorem covariance_eq (i j : ↥D) :
    projectedCovariance ν π b i j =
      ∑ ω, prior ν D ω * (discarded π b ω i - ∑ σ, prior ν D σ * discarded π b σ i) *
        (discarded π b ω j - ∑ σ, prior ν D σ * discarded π b σ j) := by
  simp only [discarded_mean, sub_zero]
  rfl

theorem covariance_square :
    hilbertSchmidt ν π b ^ 2 =
      ∑ σ, ∑ τ, prior ν D σ * prior ν D τ * ⟪discarded π b σ, discarded π b τ⟫ ^ 2 := by
  rw [hilbertSchmidt, Real.sq_sqrt (by positivity)]
  simp only [sq, PiLp.inner_apply, Real.inner_apply, Finset.sum_mul_sum,
    projectedCovariance, pairKernel]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem hs_le_moment {t : ℝ} (ht : 0 ≤ t) :
    (t * hilbertSchmidt ν π b)^2 ≤ 2 * moment ν π b t := by
  rw [mul_pow, covariance_square, moment]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
  rw [mul_left_comm, mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (prior_nonneg ν D σ) (prior_nonneg ν D τ))
  have h := Real.pow_div_factorial_le_exp _
    (mul_nonneg ht (abs_nonneg ⟪discarded π b σ, discarded π b τ⟫)) 2
  rw [mul_pow, sq_abs] at h
  norm_num [Nat.factorial] at h
  change _ ≤ 2 * Real.exp (t * |⟪discarded π b σ, discarded π b τ⟫|)
  linarith only [h]

end StressTensor.Affine.Replica
end
