module

public import UniqueCFT.Lattice.Planar.FlatSeam
public import UniqueCFT.Lattice.Narrow.Affine
public import UniqueCFT.Geometry.Pulse.FlatIntersection

/-! An intersection restricted to a compact spacetime set is a
removable flat seam. Only the reference plane has to be spacelike. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set Geometry.Wedge Geometry.Pulse

namespace Geometry.Pulse.Flat

variable {a b : Flat} {K : Set Point}

theorem frame_curve (ha : ‖a.linear‖ < 1) (hne : b ≠ a) (hk : IsCompact K) :
    Narrow.CurveCover ((a.frame ha ∘ plane) ⁻¹' (a.graph ∩ b.graph ∩ K)) := by
  obtain ⟨x, y, c, h, he⟩ := affine_section ha hne
  refine Narrow.CurveCover.affine ((bounded_section ha hk).subset
    (preimage_mono inter_subset_right)) h ?_
  exact fun z hz => (he z).mp hz.1.2

end Geometry.Pulse.Flat

namespace Entropy.Planar.FlatSeam

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a b : Flat} {K : Set Point}

/-- Explicit geometric data, including the implementing unitary. -/
def intersection (S : Geometry.Wedge.System H) (ha : ‖a.linear‖ < 1)
    (hne : b ≠ a) (hk : IsCompact K) : FlatSeam S.net (a.graph ∩ b.graph ∩ K) where
  closed := (a.graph_closed.inter b.graph_closed).inter hk.isClosed
  frame := a.frame ha
  motion := a.motion S
  covariant := a.covariant ha S
  spacelike z w h := (a.frame_spacelike ha _ _).mpr ((spacelike_plane z w).mpr h)
  horizontal := by
    rw [a.frame_graph ha]
    exact inter_subset_left.trans inter_subset_left
  curve := Flat.frame_curve ha hne hk

theorem exists_intersection (S : Geometry.Wedge.System H) (ha : ‖a.linear‖ < 1)
    (hne : b ≠ a) (hk : IsCompact K) :
    Nonempty (FlatSeam S.net (a.graph ∩ b.graph ∩ K)) :=
  ⟨intersection S ha hne hk⟩

end Entropy.Planar.FlatSeam
end UniqueCFT
end
