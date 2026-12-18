module

public import StressTensor.Affine.Replica.Covariance

/-! The site matrix used for the Hilbert–Schmidt norm is the compression
of the original signal covariance on both sides. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open QFTModel.Ising3D Translation
open UniqueCFT.Sharp (pairKernel)
open scoped RealInnerProductSpace

variable {D : Finset Site} {κ : Type} [DecidableEq κ] (ν : CriticalState)
    (π : ↥D → κ) (b : Site → ℝ)

theorem kernel_bilinear (F : State D → Space D) (x y : Space D) :
    (∑ i, ∑ j, x i * pairKernel (prior ν D) (fun i ω => F ω i) i j * y j) =
      ∑ ω, prior ν D ω * ⟪x,F ω⟫ * ⟪y,F ω⟫ := by
  simp only [pairKernel, PiLp.inner_apply, Real.inner_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem compressed_covariance (x y : Space D) :
    (∑ i, ∑ j, x i * projectedCovariance ν π b i j * y j) =
      ∑ i, ∑ j, (x - block π x) i *
        pairKernel (prior ν D) (fun i ω => signal D b ω i) i j * (y - block π y) j := by
  rw [projectedCovariance, kernel_bilinear, kernel_bilinear]
  simp only [discarded, inner_sub_right, inner_sub_left, block_adjoint]

end StressTensor.Affine.Replica
end
