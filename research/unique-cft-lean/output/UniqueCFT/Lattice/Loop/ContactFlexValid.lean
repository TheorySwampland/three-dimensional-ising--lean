module

public import UniqueCFT.Lattice.Loop.ContactFlexKeep
import Mathlib.Tactic.Linarith

/-! The complete two-margin buffer around each moving strip still
lies in the short wings. This holds through all admissible positions
of the cut, with no change in the contact radius or the guard cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Curve

variable (p : Board) {a b c : ℝ}

theorem trim_buffer (h : (p.trimmed c).Bend a b) (hbc : b < c) (i : Bool) :
    thickening (2*p.δ) (((p.trimmed c).flex h).cut i) ⊆ p.tightRail.ends i := by
  rw [LineCut.flex_cut]
  intro w hw
  obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hw
  obtain ⟨hb,_,_,he,hx,o,ho,hr⟩ := p.trim_shape h hbc hz.1 hz.2.2
  have hf : 5*p.ρ/4 ≤ orient i (side p.m z) := h.low.trans hz.2.1
  have hl : p.ρ < orient i (side p.m w) := by
    have hh : orient i (side p.m z) - orient i (side p.m w) ≤ dist z w :=
      p.rail.coord_le i z w
    linarith only [hh,hf,dist_comm w z,hd,p.thin,p.pos]
  have hu : orient i (side p.m w) < 2*p.ρ := by
    have hh : orient i (side p.m w) - orient i (side p.m z) ≤ dist w z :=
      p.rail.coord_le i w z
    linarith only [hh,hx,he,hd,p.thin,p.pos]
  have hey := abs_lt.mp ((height_dist p.m o w z).trans_lt hd)
  apply p.tight_end ho
  rcases hr with hr|hr
  · left
    have hn : ‖z‖ < p.D := (p.track.band z hb).2
    have ht := away_apex_two p.pos p.small_outer (by linarith only [p.upper])
      (show p.ρ ≤ |side p.m z| by linarith only [hf,he,p.pos])
      (y := height p.m o z) (by rw [height_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hn.le 2)
    change height p.m o z + 2*p.δ < p.D at ht
    refine outerPiece_of_rect (p.pos.trans hl) (by linarith only [hu,p.pos])
      (abs_lt.mpr ⟨by linarith only [hey.1,hr,p.thin,p.pos],
        by linarith only [hey.2,ht]⟩) ?_
    apply hl.trans_le
    have hi := Complex.abs_re_le_norm (outerFrame p.m p.D p.ρ o w)
    rw [(outerFrame_coord p.m p.D p.ρ o w).1,abs_orient,← abs_orient i] at hi
    exact (le_abs_self _).trans hi
  have ht := abs_lt.mp (p.trim_height hb hx hr)
  exact Or.inr (p.guard_tight hb hr hd hl ⟨by linarith only [hl,p.pos],hu,
    abs_lt.mpr ⟨by linarith only [ht.1,hey.1,p.thin,p.pos],
      by linarith only [ht.2,hey.2,p.thin,p.pos]⟩⟩)

theorem trimmed_flex_valid (h : (p.trimmed c).Bend a b) (hbc : b < c) (_hc : c < 2*p.ρ) :
    ((p.trimmed c).flex h).Valid := by
  refine h.valid ?_ p.valid.inlet p.valid.outlet p.left p.right
    (fun _ hz => hz.1.1) ?_ ?_ p.valid.narrow ?_ (p.trim_keep h hbc)
    (fun i => (p.trim_buffer h hbc i).trans subset_union_left)
    p.tight_valid.ends p.refined_groups
  · intro z hz
    have hh : ‖z‖ ≤ 18 := by
      rcases hz with (hz|hz)|hz
      · exact (p.first z hz).2
      · exact (p.second z hz).2
      exact p.bound_E hz.1
    change ‖z‖ + 2*p.δ ≤ 20
    linarith only [hh,p.tiny,p.thin]
  · left
    intro z hz _
    refine ⟨(p.bound_E hz.1.1).trans (by norm_num : (18:ℝ) ≤ 20),?_⟩
    intro w hw _
    exact le_of_not_gt fun hd => hw (Or.inr (p.hole_inside hz.1 hd))
  · exact fun _ hz => ⟨(p.joint_subset hz).1,fun hn => (p.joint_subset hz).2 hn.1⟩
  intro z hz he
  exact Or.inr (Or.inl (Or.inl ⟨he,(p.bound_E hz.1).trans (by norm_num)⟩))

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
