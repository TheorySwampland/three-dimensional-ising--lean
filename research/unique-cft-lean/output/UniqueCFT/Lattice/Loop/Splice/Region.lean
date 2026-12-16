module

public import UniqueCFT.Lattice.Loop.Splice.Curve
public import UniqueCFT.Lattice.Loop.Splice.Group
public import UniqueCFT.Lattice.Loop.ContactRegion
public import UniqueCFT.Lattice.Curve.ArmCover
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith

/-! Rectifiable boundaries throughout the two-station construction.
Both terminal trials are genuine restored disks at the same radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Narrow Curve Bornology

variable {g : Bend} {r b L ρ δ : ℝ}

theorem level_line (r R c : ℝ) : CurveCover {z | line r z = c ∧ ‖z‖ ≤ R} := by
  refine (((level_re c R).union (level_im c R)).union (level_norm (2*r-c) R)).mono ?_
  rintro z ⟨hz,ht⟩
  rw [line] at hz
  rcases min_choice (min z.re z.im) (2*r-‖z‖) with hh|hh
  · rcases min_choice z.re z.im with ha|ha
    · exact Or.inl (Or.inl ⟨ha.symm.trans (hh.symm.trans hz),ht⟩)
    exact Or.inl (Or.inr ⟨ha.symm.trans (hh.symm.trans hz),ht⟩)
  exact Or.inr ⟨by linarith only [hh,hz],ht⟩

theorem pad_curve (r ρ : ℝ) (j : Bool) :
    CurveCover (frontier (pad r ρ j)) ∧ IsBounded (pad r ρ j) :=
  ⟨(CurveCover.sphere _ _).mono frontier_ball_subset_sphere,isBounded_ball⟩

theorem hole_curve (r ρ : ℝ) : CurveCover (frontier (hole r ρ)) := by
  apply CurveCover.frontier_diff
    ((CurveCover.sphere _ _).mono frontier_closedBall_subset_sphere)
  exact ((pad_curve r ρ false).1.union (pad_curve r ρ true).1).mono
    ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))

theorem arm_curve (r : ℝ) (hp : 0 < ρ) (i j : Bool) :
    CurveCover (frontier (arm r ρ i j)) ∧ IsBounded (arm r ρ i j) := by
  have hs : 0 ≤ 3*ρ := by linarith only [hp]
  cases i
  · exact ⟨cover_left _ _ hs,(frame_window _ _ (window_openWing _ _ _)).bounded⟩
  exact ⟨cover_right _ _ hs,(frame_window _ _ (window_openWing _ _ _)).bounded⟩

namespace Aperture

variable (h : Aperture g r b L ρ δ)

theorem rim : CurveCover h.plan.seam :=
  (CurveCover.sphere _ _).union (CurveCover.sphere _ _)

theorem regions : h.plan.gate.Regions :=
  h.valid.regions (head_curve g h.reserve.pos b) (tail_curve g h.reserve.pos b L)
    (((CurveCover.sphere _ _).mono frontier_ball_subset_sphere).frontier_diff
      (hole_curve _ _)) (hole_curve _ _) (level_line _ _) (fun _ _ => pad_curve _ _ _)
    (fun _ _ _ => arm_curve _ h.radius _ _)

theorem regular {allowed : ℝ → Prop} {accept : Gate → Set ℂ → Set ℂ → Set ℂ → Prop}
    (ha : allowed ρ) (he : accept h.plan.gate (ball 0 r) (head g r b) (tail g r b L)) :
    RegularBridge allowed accept (ball 0 r) (tail g r b L) (head g r b) := by
  apply RegularBridge.swap
  apply RegularBridge.split h.plan.gate h.valid.cuts h.valid.opens h.rim h.regions he
  intro k _
  exact .terminal (twist (branch k)) (mark r ρ (branch k)) h.radius ha
    (go_disk r ρ (branch k)).symm Subset.rfl Subset.rfl

end Aperture
end UniqueCFT.Entropy.Sweep.Splice
end
