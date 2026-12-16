module

public import UniqueCFT.Entropy.PlaneRecord
public import UniqueCFT.Lattice.PlaneJoint

/-! Reading a small patch of spins in the finite pinned Ising joint state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Mutual

variable {n : ℕ} {k U S E : Finset PlaneSite}

theorem planePinnedJoint_readRight (hk : k ⊆ planeBox n) (p : Pattern k)
    (hd : Disjoint U S) (he : (planeBox n \ k) \ (U ∪ S) = E)
    (u : Pattern U) (s : Pattern S) (u' : Pattern U) (s' : Pattern S) :
    readRight (finiteJoint (planePinnedLaw hk p) (planeBox n \ k) hd) (u, s) (u', s') =
      if s = s' then ∑ e : Pattern E, Real.sqrt (planePinnedTable hk p u s e) *
        Real.sqrt (planePinnedTable hk p u' s e) else 0 := by
  rw [readRight_finiteJoint _ _ hd he]
  simp only [planePinnedTable_eq]

end UniqueCFT
end
