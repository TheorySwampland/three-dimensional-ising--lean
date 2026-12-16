module

public import UniqueCFT.Geometry.Crown.Partition
import Mathlib.Tactic.Linarith

/-! The opening and the four transverse cuts leave two disjoint
pairs of wings. The minimum clearance is the same for all the
discarded regions, even when the guard is much thinner than a disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Metric
variable {g : Layout} {i j : Bool} {z w : ℂ}

def depth (g : Layout) (i : Bool) (z : ℂ) := axis i (|z.re| - g.X)

theorem depth_neg (g : Layout) (i : Bool) (z : ℂ) :
    g.depth (!i) z = -g.depth i z := axis_neg _ _

theorem depth_dist (g : Layout) (i : Bool) (z w : ℂ) :
    |g.depth i z - g.depth i w| ≤ dist z w := by
  rw [depth,depth,← axis_sub,axis_abs]
  exact g.horizontal_diff z w

theorem band_keep (g : Layout) (i j : Bool) : g.band i j ⊆ g.keep i :=
  fun _ h => ⟨h.1,j,h.2.1⟩

theorem band_separated (g : Layout) (i j : Bool) :
    g.Separated (g.band i j) (g.guard i ∪ g.wing i)ᶜ := by
  intro z hz
  refine ⟨wing_bound hz.1,fun w hw => le_of_not_gt fun he => hw (.inl ⟨?_,j,z,hz,?_⟩)⟩
  · exact fun h => hw (Or.inr h)
  · rwa [dist_comm]

theorem band_depth (h : z ∈ g.band i j) : 5*g.d/4 ≤ g.depth i z := by
  rw [depth,← close_offset h.2.1]
  exact h.2.2

theorem guard_depth (h : z ∈ g.guard i) :
    6*g.d/5 < g.depth i z ∧ -(8*g.d/5) < z.im := by
  obtain ⟨_,j,w,hw,he⟩ := h
  have hd := (abs_le.mp (g.depth_dist i z w)).1
  have hi := (abs_le.mp (im_dist z w)).1
  exact ⟨by linarith only [hd,he,band_depth hw,g.d_pos,g.thin],
    by linarith only [hi,he,hw.2.1.1,g.d_pos,g.thin]⟩

theorem guard_bound (h : z ∈ g.guard i) : ‖z‖ ≤ 2*g.R := by
  obtain ⟨_,j,w,hw,he⟩ := h
  linarith only [norm_le_norm_sub_add z w,dist_eq_norm z w,he,hw.1.1.1,
    g.room,g.thin,g.d_pos,g.X_pos]

theorem opposite_depth (h : z ∈ g.wing (!i) ∪ g.joint) :
    g.depth i z ≤ 9*g.d/8 ∨ z.im < -4*g.d := by
  rcases h with hw|hj
  · cases i
    · change z ∈ g.wing true at hw
      change -(|z.re|-g.X) ≤ 9*g.d/8 ∨ _
      rcases outer_location hw with h|h|h
      · left; linarith only [h,g.d_pos]
      · exact Or.inr h
      · left; linarith only [h.2,g.d_pos]
    · change z ∈ g.wing false at hw
      change |z.re|-g.X ≤ 9*g.d/8 ∨ _
      left
      linarith only [(inner_location hw).1,g.d_pos]
  · exact Or.inl ((axis_le i _).trans (joint_location hj).1.le)

theorem away_opposite (hz : 6*g.d/5 < g.depth i z) (hy : -(8*g.d/5) < z.im)
    (hw : w ∈ g.wing (!i) ∪ g.joint) : g.δ ≤ dist z w := by
  rcases opposite_depth hw with hd|hd
  · linarith only [hz,hd,(abs_le.mp (g.depth_dist i z w)).2,g.thin,g.d_pos]
  · linarith only [hy,hd,(abs_le.mp (im_dist z w)).2,g.thin,g.d_pos]

theorem guard_separated (g : Layout) (i : Bool) :
    g.Separated (g.guard i) (g.wing (!i) ∪ g.joint) :=
  fun _ h => ⟨guard_bound h,fun _ => away_opposite (guard_depth h).1 (guard_depth h).2⟩

theorem guard_disjoint (g : Layout) : Disjoint (g.guard false) (g.guard true) := by
  apply Set.disjoint_left.mpr
  intro z h k
  have hl := (guard_depth h).1
  have hr := (guard_depth k).1
  change 6*g.d/5 < -(|z.re|-g.X) at hl
  change 6*g.d/5 < |z.re|-g.X at hr
  linarith only [hl,hr,g.d_pos]

theorem guard_exterior (g : Layout) (i : Bool) :
    g.guard i ⊆ (g.wing false ∪ g.wing true ∪ g.joint)ᶜ := by
  intro z hz hw
  apply Set.disjoint_left.mp (g.guard_separated i).disjoint hz
  rcases hw with (h|h)|h
  · cases i
    · exact (hz.1 h).elim
    · exact Or.inl h
  · cases i
    · exact Or.inl h
    · exact (hz.1 h).elim
  · exact Or.inr h

end UniqueCFT.Geometry.Crown.Layout
end
