module

public import UniqueCFT.Lattice.Strip.Window.Interior.Split
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The joint state tested on a tensor matrix is an inner product on a
single physical spin sample. The transpose acts in the first region,
the original matrix in the second, and both leave the rest untouched. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy Matrix QFTModel.Ising3D
open scoped Kronecker

theorem trace_sum {I J W : Type*} [Fintype I] [Fintype J] [Fintype W]
    {ρ : Matrix (I × J) (I × J) ℝ} (a : I → J → W → ℝ)
    (he : ∀ i j k l, ρ (i,j) (k,l) = ∑ w, a i j w * a k l w)
    (X : Matrix I I ℝ) (Y : Matrix J J ℝ) :
    (ρ * (X ⊗ₖ Y)).trace =
      ∑ i, ∑ j, ∑ w, (∑ k, X k i * a k j w) * (∑ l, Y j l * a i l w) := by
  let e : (I × J) × (I × J) × W ≃ I × J × W × I × J :=
    { toFun z := (z.1.1,z.2.1.2,z.2.2,z.2.1.1,z.1.2)
      invFun z := ((z.1,z.2.2.2.2),(z.2.2.2.1,z.2.1),z.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := e.sum_comp (fun z : I × J × W × I × J =>
    (X z.2.2.2.1 z.1 * a z.2.2.2.1 z.2.1 z.2.2.1) *
      (Y z.2.1 z.2.2.2.2 * a z.1 z.2.2.2.2 z.2.2.1))
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type] at h
  conv_rhs => simp only [Finset.sum_mul_sum]
  conv_lhs =>
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, he,
      Matrix.kronecker_apply, Finset.sum_mul]
  rw [← h]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
  ring

variable {S T V : Finset PlaneSite} (ν : CriticalState)
    (h : Disjoint S T) (hs : S ⊆ V) (ht : T ⊆ V)

def amplitude (i : Pattern S) (j : Pattern T) (w : Rest V S T) : ℝ :=
  Real.sqrt (Entropy.weight (planeLaw ν) ((joint h hs ht).symm (i,j,w)))

theorem matrix_entry (i : Pattern S) (j : Pattern T) (k : Pattern S) (l : Pattern T) :
    Mutual.finiteJoint (planeLaw ν) V h (i,j) (k,l) =
      ∑ w, amplitude ν h hs ht i j w * amplitude ν h hs ht k l w := by
  simp only [Mutual.finiteJoint, Matrix.reindex_apply, Matrix.submatrix_apply,
    reduction_apply, cylinder_split_symm, amplitude, Entropy.weight, joint, cylinder_splitThree_symm]

theorem left_act (X : Matrix (Pattern S) (Pattern S) ℝ) (i : Pattern S) (j : Pattern T)
    (w : Rest V S T) :
    Single.act ν hs Xᵀ (fun _ => 1) ((joint h hs ht).symm (i,j,w)) =
      (∑ k, X k i * amplitude ν h hs ht k j w) / amplitude ν h hs ht i j w := by
  rw [← left_split, Single.act_vacuum]
  simp only [mulVec, dotProduct, transpose_apply, Single.vacuum,
    Kosaki.Fiber.vector, PiLp.toLp_apply, left_split, amplitude]

theorem right_act (Y : Matrix (Pattern T) (Pattern T) ℝ) (i : Pattern S) (j : Pattern T)
    (w : Rest V S T) :
    Single.act ν ht Y (fun _ => 1) ((joint h hs ht).symm (i,j,w)) =
      (∑ l, Y j l * amplitude ν h hs ht i l w) / amplitude ν h hs ht i j w := by
  rw [← right_split, Single.act_vacuum]
  simp only [mulVec, dotProduct, Single.vacuum, Kosaki.Fiber.vector,
    PiLp.toLp_apply, right_split, amplitude]

theorem trace_joint (X : Matrix (Pattern S) (Pattern S) ℝ)
    (Y : Matrix (Pattern T) (Pattern T) ℝ) :
    (Mutual.finiteJoint (planeLaw ν) V h * (X ⊗ₖ Y)).trace =
      ∑ z : Pattern V, Entropy.weight (planeLaw ν) z *
        (Single.act ν hs Xᵀ (fun _ => 1) z * Single.act ν ht Y (fun _ => 1) z) := by
  rw [trace_sum _ (matrix_entry ν h hs ht), ← (joint h hs ht).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun w _ => ?_
  rw [left_act, right_act]
  have ha : 0 < amplitude ν h hs ht i j w := Real.sqrt_pos.mpr (planeLaw_weight_pos ν _)
  have he : amplitude ν h hs ht i j w ^ 2 =
      Entropy.weight (planeLaw ν) ((joint h hs ht).symm (i,j,w)) :=
    Real.sq_sqrt (planeLaw_weight_pos ν _).le
  rw [← he]
  field_simp

end UniqueCFT.StripWindow.Interior
end
