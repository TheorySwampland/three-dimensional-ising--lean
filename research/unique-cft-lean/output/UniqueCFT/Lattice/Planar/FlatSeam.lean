module

public import UniqueCFT.Lattice.Planar.CurveFrame

/-! A closed seam contained in one spacelike plane. Only the chosen
plane needs to carry a geometric unitary action. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Geometry.Wedge Geometry.Pulse Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A flat reference frame and the exceptional set of its disk cover. -/
structure FlatSeam (N : Net H) (Γ : Set Point) where
  closed : IsClosed Γ
  frame : Point ≃ₜ Point
  motion : Motion H
  covariant : ∀ U : Set Point, IsOpen U → N.alg (frame '' U) = conjugate motion (N.alg U)
  spacelike : ∀ z w : ℂ, z ≠ w → Geometry.Wedge.spacelike (frame (plane z)) (frame (plane w))
  horizontal : Γ ⊆ frame '' Set.range plane
  curve : Narrow.CurveCover ((frame ∘ plane) ⁻¹' Γ)

namespace FlatSeam

variable {N : Net H} {Γ : Set Point} (s : FlatSeam N Γ)

/-- Points on the reference plane outside its seam are strictly
spacelike to every seam point. -/
theorem away {z : ℂ} (hz : z ∉ (s.frame ∘ plane) ⁻¹' Γ)
    {q : Point} (hq : q ∈ Γ) : Geometry.Wedge.spacelike (s.frame (plane z)) q := by
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := s.horizontal hq
  exact s.spacelike _ _ fun h => hz (h.symm ▸ hq)

end FlatSeam
end UniqueCFT.Entropy.Planar
end
