module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-! Orthogonal projections onto the levels parameterized by the
logarithm of a positive eigenvalue. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.CompactBound

open Module.End
open Real (exp exp_pos)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H} {d e : ℝ} {x : H}

local instance eigen_complete (T : H →L[ℝ] H) (b : ℝ) :
    CompleteSpace (eigenspace T.toLinearMap b) :=
  (T.isClosed_eigenspace b).completeSpace_coe

def proj (T : H →L[ℝ] H) (d : ℝ) : H →L[ℝ] H :=
  (eigenspace T.toLinearMap (exp (-d))).starProjection

theorem proj_norm (T : H →L[ℝ] H) (d : ℝ) : ‖proj T d‖ ≤ 1 :=
  (eigenspace T.toLinearMap (exp (-d))).starProjection_norm_le

theorem proj_eigen (T : H →L[ℝ] H) (d : ℝ) (x : H) :
    T (proj T d x) = exp (-d) • proj T d x := by
  apply mem_eigenspace_iff.mp
  exact ((eigenspace T.toLinearMap (exp (-d))).orthogonalProjectionOnto x).property

theorem proj_self (he : T x = exp (-d) • x) : proj T d x = x :=
  Submodule.starProjection_eq_self_iff.mpr (mem_eigenspace_iff.mpr he)

theorem proj_other (ht : T.IsSymmetric) (he : T x = exp (-d) • x)
    (hne : e ≠ d) : proj T e x = 0 := by
  apply ((eigenspace T.toLinearMap (exp (-e))).starProjection_apply_eq_zero_iff).mpr
  intro y hy
  have h : exp (-e) ≠ exp (-d) := fun h => hne (neg_injective (Real.exp_injective h))
  exact ht.orthogonalFamily_eigenspaces h ⟨y,hy⟩ ⟨x,mem_eigenspace_iff.mpr he⟩

theorem proj_sum (ht : T.IsSymmetric) (he : T x = exp (-d) • x)
    {s : Finset ℝ} (hd : d ∈ s) (f : ℝ → ℝ) :
    (∑ e ∈ s, f e • proj T e x) = f d • x := by
  rw [Finset.sum_eq_single_of_mem d hd,proj_self he]
  intro e _ hne
  rw [proj_other ht he hne,smul_zero]

theorem proj_sum_zero (ht : T.IsSymmetric) (he : T x = exp (-d) • x)
    {s : Finset ℝ} (hd : d ∉ s) (f : ℝ → ℝ) :
    (∑ e ∈ s, f e • proj T e x) = 0 := by
  refine Finset.sum_eq_zero fun e h => ?_
  rw [proj_other ht he (show e ≠ d by rintro rfl; exact hd h),smul_zero]

end UniqueCFT.CompactBound
end
