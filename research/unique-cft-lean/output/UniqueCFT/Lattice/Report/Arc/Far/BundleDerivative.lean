module

public import UniqueCFT.Lattice.Report.Arc.Far.Bundle
public import UniqueCFT.Lattice.Report.Arc.Operator

/-! Projecting and differentiating an arbitrary finite bundle. The
summand for a slot contains exactly the undifferentiated product of
every other slot, including the empty remaining product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} {ι : Type*}

namespace Far

theorem dot_product (D : Differential A B) (f : ι → A) (s : Finset ι) :
    D.dot (∏ i ∈ s, f i) =
      ∑ i ∈ s, D.dot (f i) * ∏ j ∈ s.erase i, D.project (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,D.leibniz,map_prod,ih,Finset.mul_sum,Finset.sum_insert hi,
      Finset.erase_insert hi]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
    have hn : i ≠ j := fun h => hi (h ▸ hj)
    rw [Finset.erase_insert_of_ne hn,Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h)),
      mul_left_comm]

variable [Fintype ι]

def omitAt (F : ι → Local B Y) (i : ι) : Local B Y :=
  bundle (fun j : {j // j ≠ i} => F j.val)

theorem eval_omitAt (x : Site → Y) (F : ι → Local B Y) (i : ι) :
    eval x (omitAt F i) = ∏ j ∈ Finset.univ.erase i, eval x (F j) := by
  rw [omitAt,eval_bundle]
  exact (Finset.prod_subtype (p := fun j => j ≠ i) (Finset.univ.erase i)
    (fun _ => by simp) (fun j => eval x (F j))).symm

variable [FiniteDimensional ℝ B]

theorem bundle_slot (F : ι → Local B Y) (i : ι) :
    prod B Y (F i) (omitAt F i) = bundle F := by
  refine eval_ext fun x => ?_
  rw [eval_prod,eval_omitAt,eval_bundle]
  exact Finset.mul_prod_erase _ (fun j => eval x (F j)) (Finset.mem_univ i)

theorem project_bundle (D : Differential A B) (F : ι → Local A Y) :
    D.project.toLinearMap.rTensor _ (bundle F) =
      bundle (fun i => D.project.toLinearMap.rTensor _ (F i)) := by
  refine eval_ext fun x => ?_
  simp only [Differential.eval_tensor,eval_bundle,AlgHom.toLinearMap_apply,map_prod]

theorem dot_bundle (D : Differential A B) (F : ι → Local A Y) :
    D.dot.rTensor _ (bundle F) = ∑ i, prod B Y (D.dot.rTensor _ (F i))
      (omitAt (fun j => D.project.toLinearMap.rTensor _ (F j)) i) := by
  refine eval_ext fun x => ?_
  simp only [Differential.eval_tensor,eval_bundle,map_sum,eval_prod,eval_omitAt,
    AlgHom.toLinearMap_apply]
  exact dot_product D (fun i => eval x (F i)) Finset.univ

theorem tensor_shift (v : A →ₗ[ℝ] B) (y : Site) (F : Local A Y) :
    v.rTensor _ (shiftA A Y y F) = shiftA B Y y (v.rTensor _ F) := by
  refine eval_ext fun x => ?_
  rw [Differential.eval_tensor,shiftA_eval,shiftA_eval,Differential.eval_tensor]

end Far

end UniqueCFT.Report.Arc
end
