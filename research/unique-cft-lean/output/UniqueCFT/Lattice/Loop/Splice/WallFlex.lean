module

public import UniqueCFT.Lattice.Loop.Splice.Wall
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith

/-! The transverse thresholds can move while the aperture, both
terminal contacts and the exterior support are kept fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart

namespace Wall

variable {g : Bend} {r b L ρ δ a d : ℝ}
    (w : Wall g r b L ρ δ) (H : w.rail.Bend a d)

theorem flex_retained (i : Bool) :
    (w.rail.flex H).keep i ⊆ w.rail.ends i ∪ w.rail.seam := by
  rw [LineCut.flex_keep]
  rintro z ⟨hz,hb⟩
  have hh : w.rail.coord i z ≤ 7*ρ/4 := hb.trans H.high
  obtain ⟨j,hj,hy,_⟩ := w.local_band hz hh
  exact w.base.rect (hj.symm ▸ hz.2.2) (hj.trans_lt
    (hh.trans_lt (by linarith only [w.base.radius]))) hy hz.2.1

theorem flex_buffer (i : Bool) :
    thickening (2*w.rail.δ) ((w.rail.flex H).cut i) ⊆ w.rail.ends i ∪ w.rail.seam := by
  rw [LineCut.flex_cut]
  intro z hz
  obtain ⟨v,⟨hv,ha,hb⟩,hd⟩ := mem_thickening_iff.mp hz
  change dist z v < 2*δ at hd
  have h₁ : w.rail.coord i v ≤ 7*ρ/4 := hb.trans H.high
  have h₂ : 5*ρ/4 ≤ w.rail.coord i v := H.low.trans ha
  obtain ⟨j,hj,_,hy⟩ := w.local_band hv h₁
  have h₃ := hy (by linarith only [h₂,w.base.radius])
  have hc : |orient i (cross j z) - orient i (cross j v)| < 2*δ := by
    rw [orient_dist]
    exact (cross_lip j z v).trans_lt hd
  rw [hj] at hc
  have hm := (along_lip j z v).trans_lt hd
  refine w.base.rect (i := i) (j := j) ?_ ?_ ?_ ?_
  · linarith only [(abs_lt.mp hc).1,h₂,w.base.thin,w.base.positive]
  · linarith only [(abs_lt.mp hc).2,h₁,w.base.thin,w.base.positive]
  · rw [abs_lt] at h₃ hm ⊢
    constructor <;> linarith only [hm.1,hm.2,h₃.1,h₃.2]
  intro ht
  have he := (le_abs_self _).trans_lt ((show |w.rail.coord i z| = |line r z| from
    abs_orient i _).trans_lt (w.base.narrow ht))
  have hu := w.rail.coord_le i v z
  rw [dist_comm] at hu
  linarith only [hu,he,hd,h₂,w.base.thin,w.base.positive]

theorem flex_valid : (w.rail.flex H).Valid :=
  H.valid (fun _ hz => w.support_bound hz) w.inlet w.outlet w.windows.base_left.symm
    w.windows.base_right.symm w.base.hole_inside w.hole_deep w.base.middle
    (fun _ hz => (w.base.narrow hz).le) (fun _ hz => w.base.on_axis hz)
    (w.flex_retained H) (w.flex_buffer H) w.base.ends w.base.separated

theorem flex_regions : (w.rail.flex H).gate.Regions :=
  (w.flex_valid H).regions w.left_curve w.right_curve
    (((CurveCover.sphere _ _).mono frontier_ball_subset_sphere).frontier_diff
      (hole_curve _ _)) (hole_curve _ _) (H.level (level_line _ _))
    (fun _ _ => pad_curve _ _ _) (fun _ _ _ => arm_curve _ w.base.radius _ _)

end Wall
end UniqueCFT.Entropy.Sweep.Splice
end
