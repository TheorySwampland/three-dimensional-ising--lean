module

public import UniqueCFT.Lattice.PlanePin
public import UniqueCFT.Entropy.StatePin

/-! Conditioning the real Gibbs law agrees with reading a finite pattern
in the abstract binary-field construction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy MeasureTheory

variable {n : ℕ} {k s : Finset PlaneSite} (hk : k ⊆ planeBox n) (p : Pattern k)

include hk in
theorem planeBox_weight_pos : 0 < weight (planeBoxLaw n) p :=
  planeBoxLaw_cylinder_pos hk p

theorem planePinnedLaw_eq : planePinnedLaw hk p = PinnedLaw (planeBoxLaw n) p := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [pinned_toMeasure _ p (planeBox_weight_pos hk p).ne']
  rfl

theorem planePinned_weight_eq (hs : s ⊆ planeBox n) (x : Pattern s) :
    weight (planePinnedLaw hk p) x = planePinnedWeight hk p hs x / planePinnedPartition hk p :=
  planePinnedLaw_apply hk p (measurableSet_cylinder x)

theorem planePinned_weight_pos (hs : s ⊆ planeBox n) (hd : Disjoint k s) (x : Pattern s) :
    0 < weight (planePinnedLaw hk p) x := by
  rw [planePinned_weight_eq hk p hs]
  exact div_pos (planePinnedWeight_pos hk p hs hd x) (planePinnedPartition_pos hk p)

theorem planePinnedLaw_pinned (hs : s ⊆ planeBox n) (hd : Disjoint k s) (x : Pattern s) :
    PinnedLaw (planePinnedLaw hk p) x =
      planePinnedLaw (Finset.union_subset hk hs) ((split hd rfl).symm (p, x)) := by
  rw [planePinnedLaw_eq, planePinnedLaw_eq, pinned_pinned _ hd rfl]

end UniqueCFT
end
