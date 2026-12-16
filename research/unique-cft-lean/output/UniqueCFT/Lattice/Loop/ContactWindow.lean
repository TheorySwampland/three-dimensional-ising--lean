module

public import UniqueCFT.Lattice.Loop.ContactSeparation
public import UniqueCFT.Entropy.Curve.Lower
public import UniqueCFT.Lattice.Planar.SeamLimit

/-!
The annular interaction and all eight mixed differences are pairs of
bounded circular sweeps. Their open wings are positively separated.
All three free boundaries are covered by the circles of the two sweeps,
including the seams left after taking the open differences.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Real Metric UniqueCFT.Geometry Narrow Bornology

structure ContactPair (A B : Set ℂ) : Prop where
  first : IsOpen A
  second : IsOpen B
  bounded_first : IsBounded A
  bounded_second : IsBounded B
  cover_first : CurveCover (frontier A)
  cover_second : CurveCover (frontier B)
  separate : Disjoint (closure (A \ B)) (closure (B \ A))

namespace ContactPair

variable {A B : Set ℂ} (h : ContactPair A B)

theorem symm (h : ContactPair A B) : ContactPair B A :=
  ⟨h.second,h.first,h.bounded_second,h.bounded_first,h.cover_second,h.cover_first,
    h.separate.symm⟩

include h

theorem windows : Curve.Windows (A ∩ B) (A \ closure B) (B \ closure A) := by
  refine ⟨h.first.inter h.second,h.first.sdiff isClosed_closure,h.second.sdiff isClosed_closure,
    h.bounded_first.subset inter_subset_left,h.bounded_first.subset sdiff_subset,
    h.bounded_second.subset sdiff_subset,?_,?_,?_⟩
  · exact disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (subset_closure h₁.2)
  · exact disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (subset_closure h₁.1)
  exact disjoint_left.mpr fun _ h₁ h₂ => h₁.2 (subset_closure h₂.1)

theorem disjoint_closure :
    Disjoint (closure (A \ closure B)) (closure (B \ closure A)) :=
  h.separate.mono (closure_mono (sdiff_subset_sdiff_right subset_closure))
    (closure_mono (sdiff_subset_sdiff_right subset_closure))

theorem cover_base : CurveCover (frontier (A ∩ B)) :=
  (h.cover_first.union h.cover_second).mono ((frontier_inter_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))

theorem cover_left : CurveCover (frontier (A \ closure B)) :=
  h.cover_first.frontier_diff (h.cover_second.mono frontier_closure_subset)

theorem cover_right : CurveCover (frontier (B \ closure A)) := h.symm.cover_left

end ContactPair

def stepFirst (d r : ℝ) (j : ℕ) := region d r 0 (j*angleWidth)
def stepSecond (d r : ℝ) (j : ℕ) := region d r angleWidth ((j+1:ℝ)*angleWidth)

variable {d r : ℝ} {j : ℕ}

theorem Gap.contact_step (h : Gap d r) (hj : j ∈ Finset.Ico 4 12) :
    ContactPair (stepFirst d r j) (stepSecond d r j) :=
  ⟨region_open _ _ _ _,region_open _ _ _ _,(window _ _ _ _).bounded,
    (window _ _ _ _).bounded,h.frontier_cover _ _,h.frontier_cover _ _,h.piece_separated hj⟩

theorem Gap.contact_gap (h : Gap d r) : ContactPair (long₁ d r) (long₂ d r) :=
  ⟨region_open _ _ _ _,region_open _ _ _ _,(window _ _ _ _).bounded,
    (window _ _ _ _).bounded,h.frontier_cover _ _,h.frontier_cover _ _,h.gap_separated⟩

end UniqueCFT.Entropy.Sweep.ArcLoop
end
