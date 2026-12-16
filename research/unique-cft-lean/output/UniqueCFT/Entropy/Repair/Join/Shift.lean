module

public import UniqueCFT.Entropy.Repair.Branch
public import UniqueCFT.Geometry.Repair.Coordinates
import Mathlib.Tactic.Ring

/-! Translate along a signed circle before taking the local frame.
The offset chart is independent of both the curvature sign and the
choice of traversal direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join

open Geometry Geometry.CapGraph Real

variable {N s δ : ℝ}

theorem shift (_hn : 0 < N) (hs : s ≠ 0) (hd : δ = -1 ∨ δ = 1) (p : Plane) (θ x : ℝ)
    (z : ℂ) :
    frame N (RepairField.position p θ s δ x) (θ+δ*sign s*x) s δ z =
      frame N p θ s δ (RepairArc.chart (N*|s|) x z) := by
  rw [RepairArc.chart_eq]
  rcases hs.lt_or_gt with hs|hs <;> rcases hd with rfl|rfl <;>
    apply Complex.ext <;>
    simp [frame,face,turn_re,turn_im,RepairField.position,circleArc,arcEnd,asComplex,normal,
      sign_of_pos,sign_of_neg,abs_of_pos,abs_of_neg,hs,Real.sin_add,Real.cos_add] <;> ring

end UniqueCFT.Entropy.Repair.Join
end
