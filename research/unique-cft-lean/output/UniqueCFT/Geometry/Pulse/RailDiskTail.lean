module

public import UniqueCFT.Geometry.Pulse.RailDisk
public import UniqueCFT.Geometry.Pulse.RailCap
import Mathlib.Tactic.Linarith

/-! The common tails stay spacelike to the moving planar disk
translated to any center on the horizontal segment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {R L e : ℝ} {p q : Point}

theorem spacelike_disk_tails_at (he : e ∈ Icc 0 L)
    (hp : p ∈ disk R) (hq : q ∈ tails (2*R) L) :
    spacelike (railFrame R (move e 0 0 p)) q := by
  refine moved_plane_space _ _ _ _ hp fun z hz => space_symm ?_
  refine spacelike_of_shadow (U := tailWindow (2*R) L) hq fun w hw => ?_
  have h : railFrame R (move e 0 0 (plane z)) = plane ⟨z.re+e,R-z.im⟩ := by
    simp [railFrame, move, plane]
  rw [h, spacelike_plane]
  intro h'
  subst w
  have hd : |z.re| < capWidth (2*R) (R-z.im) := by
    have hx := (sq_lt_sq₀ (norm_nonneg z) ((norm_nonneg z).trans hz.le)).mpr hz
    rw [Complex.sq_norm, Complex.normSq_apply] at hx
    rw [capWidth, Real.lt_sqrt (abs_nonneg _), sq_abs]
    linarith only [hx]
  have he' : z.re + e < -capWidth (2*R) (R-z.im) ∨
      L + capWidth (2*R) (R-z.im) < z.re + e := hw.2.2
  rcases he' with h₁ | h₁ <;> linarith only [h₁, he.1, he.2, (abs_lt.mp hd).1, (abs_lt.mp hd).2]

theorem spacelike_disk_tails (hL : 0 ≤ L) (hp : p ∈ disk R) (hq : q ∈ tails (2*R) L) :
    spacelike (railFrame R p) q := by
  simpa only [move_zero] using spacelike_disk_tails_at (left_mem_Icc.mpr hL) hp hq

theorem spacelike_terminal_tails (hL : 0 ≤ L) (hp : p ∈ disk R) (hq : q ∈ tails (2*R) L) :
    spacelike (railFrame R (move L 0 0 p)) q :=
  spacelike_disk_tails_at (right_mem_Icc.mpr hL) hp hq

end UniqueCFT.Geometry.Pulse
end
