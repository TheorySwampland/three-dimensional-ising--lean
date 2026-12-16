module

public import UniqueCFT.Lattice.Collar.Cut
import Mathlib.Tactic.Linarith

/-! Every kept point lies in its assigned contact. At the transverse
cut the vertical margin persists on the entire guard neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band.Size

open Entropy Entropy.Sweep Entropy.Sweep.Curve Set Metric

variable {s r t η u ρ δ : ℝ} {z : ℂ} {i : Bool}
    (g : Size s r t η u ρ δ)

theorem across_coord (i : Bool) (z : ℂ) : |g.plan.coord i z| = |across t u z| :=
  abs_orient _ _

theorem outside_pad (hz : z ∉ g.plan.joint) (j : Bool) :
    ρ ≤ dist z (anchor r t u ρ j) := by
  rw [g.pair_eq] at hz
  exact le_of_not_gt fun he => hz (pair_mem (j := j) he)

theorem on_axis (hz : z ∈ g.plan.B \ g.plan.hole) (hx : g.plan.x z = 0) :
    z ∈ g.plan.joint ∪ g.plan.seam := by
  have hs : z ∈ g.plan.support := .inr hz
  by_cases hj : z ∈ g.plan.joint
  · exact .inl hj
  have hy := g.strip (g.lower hs hj).le (g.upper hs)
    (by change across t u z = 0 at hx; rw [hx,abs_zero]; linarith only [g.width_pos])
  obtain ⟨j,hf⟩ := choose_face z
  rw [g.pair_eq]
  exact .inl (pair_mem (g.in_pad r ρ hf hx hy))

theorem retained (i : Bool) :
    g.plan.keep i ⊆ g.plan.ends i ∪ g.plan.seam := by
  intro z hz
  obtain ⟨j,hf⟩ := choose_face z
  have hx : g.plan.coord i z ≤ 3*ρ/2 := hz.2
  have hp := hz.1.2.2
  refine g.ends_rect hf hp (by change g.plan.coord i z < _; linarith only [hx,g.width_pos])
    (g.strip (g.lower hz.1.1 hz.1.2.1).le (g.upper hz.1.1) ?_) (g.outside_pad hz.1.2.1 j)
  rw [← g.across_coord i,abs_of_pos hp]
  linarith only [hx,g.width_pos]

theorem retained_buffer (i : Bool) :
    thickening (2*g.plan.δ) (g.plan.cut i) ⊆ g.plan.ends i ∪ g.plan.seam := by
  intro z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
  change dist z w < 2*(δ/2) at hd
  rw [show (2:ℝ)*(δ/2) = δ by ring] at hd
  have hq : g.plan.coord i w ≤ 3*ρ/2 := hw.1.2
  have hq' : 5*ρ/4 ≤ g.plan.coord i w := hw.2
  have hx : ρ < g.plan.coord i z := by
    have hm := g.plan.coord_le i w z
    rw [dist_comm] at hm
    linarith only [hm,hq',hd,g.buffer_small,g.gap_pos]
  have hu : g.plan.coord i z < 2*ρ := by
    linarith only [g.plan.coord_le i z w,hq,hd,g.buffer_small,g.gap_pos]
  have hl : r-ρ-δ ≤ ‖z‖ := by
    have hm := dist_triangle w z 0
    rw [dist_comm w z,dist_zero_right,dist_zero_right] at hm
    linarith only [hm,hd,g.lower hw.1.1.1 hw.1.1.2.1]
  have hr : ‖z‖ ≤ r+δ := by
    have hm := dist_triangle z w 0
    rw [dist_zero_right,dist_zero_right] at hm
    linarith only [hm,hd,g.upper hw.1.1.1]
  obtain ⟨j,hf⟩ := choose_face z
  have hp := g.width_pos.trans hx
  have hv : |across t u z| ∈ Icc ρ (2*ρ) := by
    rw [← g.across_coord i,abs_of_pos hp]
    exact ⟨hx.le,hu.le⟩
  refine g.ends_rect hf hp (by change g.plan.coord i z < _; linarith only [hu,g.width_pos])
    (g.buffer hl hr hv) (g.outside_pad ?_ j)
  exact fun hh => (g.joint_narrow hh).not_ge hv.1

theorem deep : g.plan.gate.separated g.plan.hole (g.plan.U ∪ g.plan.B)ᶜ := by
  left
  intro z hz _
  have hn : ‖z‖ ≤ r-ρ := by simpa only [mem_closedBall,dist_zero_right] using hz.1
  change ‖z‖ ≤ 2*r ∧ _
  refine ⟨by linarith only [hn,g.pos,g.width_pos],?_⟩
  intro w hw _
  change δ/2 ≤ dist z w
  have hs : s ≤ ‖w‖ := by
    exact le_of_not_gt fun hh => hw (.inr (ball_base _ _ _ _ (by rwa [mem_ball,dist_zero_right])))
  have he := dist_triangle w z 0
  rw [dist_comm w z,dist_zero_right,dist_zero_right] at he
  linarith only [hs,he,hn,g.depth,g.gap_pos]

end UniqueCFT.Geometry.Collar.Band.Size
end
