module

public import UniqueCFT.Lattice.Collar.Outer
public import UniqueCFT.Lattice.Curve.Flex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform contact geometry across the entire movable range of
thresholds. Even the largest retained band, thickened at a cut, stays
inside the transverse strip of width two terminal radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band.Size

open Entropy Entropy.Sweep Entropy.Sweep.Curve Set Metric

variable {s r t η u ρ δ : ℝ} {z w : ℂ} {i : Bool} {U V : Set ℂ}
    (g : Size s r t η u ρ δ)

theorem wide_retained (hz : z ∈ g.plan.wing i) (hx : g.plan.coord i z ≤ 7*ρ/4) :
    z ∈ g.plan.ends i ∪ g.plan.seam := by
  obtain ⟨j,hf⟩ := choose_face z
  have hp := hz.2.2
  refine g.ends_rect hf hp (by change g.plan.coord i z < _; linarith only [hx,g.width_pos])
    (g.strip (g.lower hz.1 hz.2.1).le (g.upper hz.1) ?_) (g.outside_pad hz.2.1 j)
  rw [← g.across_coord i,abs_of_pos hp]
  linarith only [hx,g.width_pos]

theorem wide_buffer (hw : w ∈ g.plan.wing i) (hq' : 5*ρ/4 ≤ g.plan.coord i w)
    (hq : g.plan.coord i w ≤ 7*ρ/4) (hd : dist z w < 2*g.plan.δ) :
    z ∈ g.plan.ends i ∪ g.plan.seam := by
  change dist z w < 2*(δ/2) at hd
  rw [show (2:ℝ)*(δ/2) = δ by ring] at hd
  have hx : ρ < g.plan.coord i z := by
    have hm := g.plan.coord_le i w z
    rw [dist_comm] at hm
    linarith only [hm,hq',hd,g.buffer_small,g.gap_pos]
  have hu : g.plan.coord i z < 2*ρ := by
    linarith only [g.plan.coord_le i z w,hq,hd,g.buffer_small,g.gap_pos]
  have hl : r-ρ-δ ≤ ‖z‖ := by
    have hm := dist_triangle w z 0
    rw [dist_comm w z,dist_zero_right,dist_zero_right] at hm
    linarith only [hm,hd,g.lower hw.1 hw.2.1]
  have hr : ‖z‖ ≤ r+δ := by
    have hm := dist_triangle z w 0
    rw [dist_zero_right,dist_zero_right] at hm
    linarith only [hm,hd,g.upper hw.1]
  obtain ⟨j,hf⟩ := choose_face z
  have hp := g.width_pos.trans hx
  have hv : |across t u z| ∈ Icc ρ (2*ρ) := by
    rw [← g.across_coord i,abs_of_pos hp]
    exact ⟨hx.le,hu.le⟩
  refine g.ends_rect hf hp (by change g.plan.coord i z < _; linarith only [hu,g.width_pos])
    (g.buffer hl hr hv) (g.outside_pad ?_ j)
  exact fun hh => (g.joint_narrow hh).not_ge hv.1

theorem outer_wide (h : AcrossDisk r t u ρ U V) (hz : z ∈ (g.outer U V).wing i)
    (hh : (g.outer U V).coord i z ≤ 7*ρ/4) : z ∈ g.plan.wing i := by
  have hp : 0 < g.plan.coord i z := hz.2.2
  have hx : |across t u z| < 2*ρ := by
    change g.plan.coord i z ≤ 7*ρ/4 at hh
    rw [← g.across_coord i,abs_of_pos hp]
    linarith only [hh,g.width_pos]
  have hj : z ∉ g.plan.joint := hz.2.1
  refine ⟨.inr ?_,hj,hp⟩
  rcases hz.1 with (hu|hv)|hb
  · exact (hx.not_ge ((h.left z hu).2.2.trans (le_abs_self _))).elim
  · exact (hx.not_ge (by linarith only [(h.right z hv).2.2,neg_le_abs (across t u z)])).elim
  have hn : ‖z‖ < r := by simpa only [outer,mem_ball,dist_zero_right] using hb.1
  rw [g.pair_eq] at hj
  have hl : r-ρ < ‖z‖ :=
    lt_of_not_ge fun he => hb.2 ⟨by rwa [mem_closedBall,dist_zero_right],hj⟩
  exact ⟨g.band_base hn hl.le hx.le,hb.2⟩

end UniqueCFT.Geometry.Collar.Band.Size
end
