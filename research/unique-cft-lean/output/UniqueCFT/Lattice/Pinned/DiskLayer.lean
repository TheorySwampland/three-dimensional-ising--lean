module

public import UniqueCFT.Lattice.Pinned.DiskCover
public import UniqueCFT.Lattice.Mixing.ShellStack
public import UniqueCFT.Lattice.ExternalField.PlaneLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The background odds cost of the two circular separating shells.
Each dyadic layer uses the same finite-dimensional patch bound, with
only the count of patches depending on the radius and the layer scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneShell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Entropy
open Record

/-- Constants are simultaneous over the two shells, the background
field, all box sizes, positions, and rotations. -/
theorem exists_disk_cover (ν : CriticalState) :
    ∃ b C : ℝ, 8 ≤ b ∧ 0 < C ∧
    ∀ (n : ℕ) (ω : Circle × ℂ) (R a : ℝ), 0 ≤ R → b ≤ a →
    ∀ S T : Finset ↥(box n), (∀ i ∈ S, 0 ≤ i.val 0) →
      (∀ i ∈ S, H i.val ≤ 2 * R + 13 * a ∧ |diskR ω R i.val| ≤ 13 * a + H i.val) →
      (∀ i ∈ S, ∀ j ∈ T, a + H i.val ≤ 32 * (latticeRadius (j.val - i.val) : ℝ)) →
      BackgroundBound S T (Real.exp (C * (1 + 2 * R / a))) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_layer_bound_of_cells.{0} ν
  refine ⟨max 8 b, 15 * C, le_max_left _ _, by positivity, ?_⟩
  intro n ω R a hR ha S T h₁ h₂ h₃
  have ha' : b ≤ a := (le_max_right 8 b).trans ha
  have ha₀ : 0 < a := by linarith only [hb, ha']
  refine stack_level (diskR ω R) (2 * R) (by positivity) ha₀ hC.le h₁ h₂ h₃ ?_
  intro s hs P hP hH hr hsep
  have hs' := ha₀.trans_le hs
  exact h n ω (2 * R) s (by positivity) (ha'.trans hs)
    (inDiskCell ω R s) (disk_count hR hs')
    (fun _ _ _ => inDiskCell.width hs'.le) P T hP hH
    (fun i hi => exists_diskCell hs' (hr i hi)) hsep

end UniqueCFT.PlaneShell
end
