module

public import UniqueCFT.Lattice.Report.Arc.Far.BundleDerivative
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Band
import Mathlib.Tactic.Abel

/-! Exact regrouping of the two approaching insertions. Their
relative displacement is measured from the retained lattice node.
The other insertions are identical in every term. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile
open Rigidity.Profile.Short (Nodes gapGrid)
open scoped TensorProduct

variable {ι : Type*} {B Y : Type} [Fintype ι]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]

def outside (i : ι) (z : Nodes ι) (J : Option ι → Local B Y) :=
  Far.omitAt (fun j => shiftA B Y (placeGrid z (some j)) (J (some j))) i

def center (i : ι) (z : Nodes ι) (J : Option ι → Local B Y) :=
  prod B Y (J (some i)) (shiftA B Y (gapGrid i z) (J none))

theorem near_bundle (i : ι) (z : Nodes ι) (J : Option ι → Local B Y) :
    Far.bundle (fun j => shiftA B Y (placeGrid z j) (J j)) =
      prod B Y (outside i z J) (shiftA B Y (placeGrid z (some i)) (center i z J)) := by
  let X := fun j => shiftA B Y (placeGrid z (some j)) (J (some j))
  have he : shiftA B Y (placeGrid z (some i)) (center i z J) =
      prod B Y (X i) (shiftA B Y (placeGrid z none) (J none)) := by
    rw [center,shift_prod,shift_shift,gapGrid,add_sub_cancel]
  rw [he]
  apply eval_ext
  intro y
  have hv := congrArg (eval y) (Far.bundle_slot X i)
  rw [eval_prod,Far.eval_bundle] at hv
  rw [Far.eval_bundle,Fintype.prod_option,eval_prod,eval_prod]
  change _ * (∏ j, eval y (X j)) = eval y (Far.omitAt X i) * _
  rw [←hv]
  ac_rfl

theorem near_channel (i : ι) (z : Nodes ι) (J : Option ι → Local B Y)
    (G : ι → Local B Y) (he : ∀ j, j ≠ i → G j = J (some j)) :
    Far.bundle (fun j => shiftA B Y (placeGrid (dropGrid z) j) (G j)) =
      prod B Y (outside i z J) (shiftA B Y (placeGrid z (some i)) (G i)) := by
  let X := fun j => shiftA B Y (placeGrid (dropGrid z) j) (G j)
  have hv : Far.omitAt X i = outside i z J := by
    unfold outside Far.omitAt
    congr 1
    funext j
    rw [show X j.val = shiftA B Y (placeGrid z (some j.val)) (G j.val) by rfl,
      he j.val j.property]
  rw [← Far.bundle_slot _ i,prod_comm,←hv]
  rfl

end UniqueCFT.Report.Profile
end
