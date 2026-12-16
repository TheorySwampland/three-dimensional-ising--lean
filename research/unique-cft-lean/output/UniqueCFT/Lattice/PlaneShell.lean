module

public import UniqueCFT.Lattice.Pinned.Coordinate
public import UniqueCFT.Lattice.Plane
public import UniqueCFT.Entropy.Pinned.Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Rectangular shells in a rotated observation frame

The signed maximum-coordinate excess r is nonpositive on the rectangle.
The inner shell slopes toward the center. The outer shell slopes away
from it and is capped at a height controlled by the longer side.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneShell

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Entropy Entropy.Partition

/-- Signed excess over the four sides of a rectangle. -/
def r (ω : Circle × ℂ) (x y l t : ℝ) (i : Site) : ℝ :=
  max (max (x - X ω i) (X ω i - x - l)) (max (y - Y ω i) (Y ω i - y - t))

variable (ω : Circle × ℂ) (x y l t : ℝ) (i : Site)

theorem r_lower : -(max l t) / 2 ≤ r ω x y l t i := by
  have h := le_max_left (x - X ω i) (X ω i - x - l)
  have h' := le_max_right (x - X ω i) (X ω i - x - l)
  exact le_trans (by linarith [le_max_left l t]) (le_max_left _ _)

theorem project_embed (p : PlaneSite) : ![(planeEmbed p) 1, (planeEmbed p) 2] = p := by
  funext j
  fin_cases j <;> rfl

theorem r_plane (p : PlaneSite) :
    r ω x y l t (planeEmbed p) =
      max (max (x - (Sweep.position ω p).re) ((Sweep.position ω p).re - x - l))
        (max (y - (Sweep.position ω p).im) ((Sweep.position ω p).im - y - t)) := by
  simp only [r, X, Y, project_embed]

theorem H_plane (p : PlaneSite) : H (planeEmbed p) = 0 := by simp [H, planeEmbed]

theorem r_of_inRectangle {ω : Circle × ℂ} {x y l t : ℝ} {p : PlaneSite}
    (h : InRectangle x y l t (Sweep.position ω p)) : r ω x y l t (planeEmbed p) ≤ 0 := by
  rw [r_plane, max_le_iff, max_le_iff, max_le_iff]
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem r_of_outside {ω : Circle × ℂ} {x y l t d : ℝ} {p : PlaneSite}
    (h : Outside x y l t d (Sweep.position ω p)) : d ≤ r ω x y l t (planeEmbed p) := by
  rw [r_plane, le_max_iff, le_max_iff, le_max_iff]
  rcases h with h | h | h | h
  · exact Or.inl (Or.inl (by linarith))
  · exact Or.inl (Or.inr (by linarith))
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

end UniqueCFT.PlaneShell
end
