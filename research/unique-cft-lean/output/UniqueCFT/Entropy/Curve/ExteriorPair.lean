module

public import UniqueCFT.Entropy.Curve.Pair
import Mathlib.Tactic.Ring

/-! The information between H and the full exterior of X ∪ H,
expressed by three finite entropy readings. In a reversed cut the
hole itself is the exterior and the same identity is applied with
the other endpoint bounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Geometry Set

def exteriorPair (S : Finset Site → ℝ) (N : ℝ) (H X : Set ℂ) :=
  planeReading S (magnify N H) + planeReading S (magnify N (X ∪ H)) -
    planeReading S (magnify N X)

theorem exteriorPair_sub (S : Finset Site → ℝ) (N : ℝ) (H X C : Set ℂ) :
    exteriorPair S N H X - exteriorPair S N H (X ∪ C) = reading S N X H C := by
  rw [exteriorPair,exteriorPair,reading,conditional,
    show X ∪ C ∪ H = X ∪ H ∪ C by ac_rfl]
  simp only [magnify,image_union]
  ring

theorem exteriorPair_reverse (S : Finset Site → ℝ) (N : ℝ) (X C D : Set ℂ) :
    exteriorPair S N (C ∪ D) X - exteriorPair S N D (X ∪ C) =
      planeReading S (magnify N (C ∪ D)) + planeReading S (magnify N (X ∪ C)) -
        planeReading S (magnify N X) - planeReading S (magnify N D) := by
  rw [exteriorPair,exteriorPair,union_assoc X C D]
  ring

end UniqueCFT.Entropy.Sweep.Curve
end
