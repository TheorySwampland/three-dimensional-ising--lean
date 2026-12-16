module

public import UniqueCFT.Entropy.StatePinPure
public import UniqueCFT.Lattice.PlanePure
public import UniqueCFT.Lattice.PlaneSupport

/-! Purity survives any finite spin measurement, separately on each
outcome of the actual critical plane. -/

@[expose] public section
namespace UniqueCFT

open Entropy QFTModel.Ising3D

variable (ν : CriticalState) {k : Finset PlaneSite} (p : Pattern k)

theorem planePinned_farMixing : FarMixing (PinnedLaw (planeLaw ν) p) := by
  intro s D hD
  obtain ⟨u, hu, h⟩ := planeLaw_farOdds ν (k ∪ s) hD
  refine ⟨u, Finset.subset_union_right.trans hu, fun t ht => ?_⟩
  exact jointWeight_le_of_crossRatio (pinned_crossRatio p (planeLaw_weight_pos ν p).ne'
    (zero_le_one.trans hD.le) (h t ht))

theorem planePinnedPure : PureState (PinnedLaw (planeLaw ν) p) :=
  (planePinned_farMixing ν p).pureState

end UniqueCFT
