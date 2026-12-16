module

public import UniqueCFT.Lattice.Loop.ContactHole
import Mathlib.Tactic.Linarith

/-!
At the cut, both ends of each bridge have room for the guard. On the
outer bridge the transverse cut is strictly below the supporting line.
On the inner bridge it is contained between the two sides of a fixed
rectangle.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Curve

variable (p : Board) {z w : ℂ} {o i : Bool}

theorem keep_shape (hz : z ∈ p.rail.keep i) :
    z ∈ p.E ∧ z ∉ p.rail.joint ∧ 0 < orient i (side p.m z) ∧
    |side p.m z| = orient i (side p.m z) ∧ |side p.m z| ≤ 3*p.ρ/2 ∧
    ∃ o, p.active o ∧ (p.D-3*p.ρ/2 < height p.m o z ∨ p.innerBand o z) := by
  have hp : 0 < orient i (side p.m z) := hz.1.2.2
  have he : |side p.m z| = orient i (side p.m z) :=
    (abs_orient i _).symm.trans (abs_of_pos hp)
  have hw : |side p.m z| ≤ 3*p.ρ/2 := he.trans_le hz.2
  have hu : |side p.m z| < 2*p.ρ := by linarith only [hw,p.pos]
  have hb : z ∈ p.E \ p.hole := by
    rcases hz.1.1 with hh|hh
    · rcases hh with hh|hh
      · exact (hu.not_ge ((p.first z hh).1.trans (le_abs_self _))).elim
      exfalso
      linarith only [(abs_lt.mp hu).1,(p.second z hh).1]
    exact hh
  have hr : p.retained z := by_contra fun hn => hb.2 ⟨hb.1,hu,hn⟩
  obtain ⟨o,ho,hx⟩ := hr
  refine ⟨hb.1,hz.1.2.1,hp,he,hw,o,ho,?_⟩
  rcases hx with hx|hx|hx
  · exact Or.inl hx
  · exact (hz.1.2.1 (p.in_joint ho (Or.inl hx))).elim
  exact Or.inr hx

theorem inner_height (hz : z ∈ p.E) (hx : |side p.m z| ≤ 3*p.ρ/2) (hi : p.innerBand o z) :
    |height p.m o z-p.L| < 3*p.ρ := by
  have hp := abs_lt.mp hi.1
  have hw : |side p.m z| ≤ 2*p.ρ := by linarith only [hx,p.pos]
  have h₁ : 0 ≤ height p.m o z := by linarith only [hp.1,p.small_inner,p.pos]
  have h₂ : p.L < ‖z‖ := (p.track.band z hz).1
  have hl := near_arc p.pos p.small_inner h₁ hw (by
    rw [height_sq]
    exact pow_le_pow_left₀ (by linarith only [p.lower]) h₂.le 2)
  have hu := near_arc p.pos (D := 10*p.ρ) (by linarith only [p.pos])
    (by linarith only [hp.2,p.pos] : 0 ≤ -(height p.m o z-(p.L+12*p.ρ))) hw
    (by rw [neg_sq]; exact hi.2.le)
  exact abs_lt.mpr ⟨by linarith only [hl,p.pos],by linarith only [hu]⟩

theorem keep_ends (i : Bool) : p.rail.keep i ⊆ p.rail.ends i ∪ p.rail.seam := by
  intro z hz
  obtain ⟨hb,hj,hp,he,hw,o,ho,hr⟩ := p.keep_shape hz
  rcases hr with hr|hr
  · have hn : p.ρ ≤ ‖outerFrame p.m p.D p.ρ o z‖ := by
      apply le_of_not_gt
      intro hu
      exact hj (p.in_joint ho (Or.inl (by rw [outerBase,mem_preimage,mem_ball,dist_zero_right]; exact hu)))
    rcases hn.eq_or_lt with hn|hn
    · exact Or.inr (rim_mem_portSeam hn.symm)
    have hu : ‖z‖ < p.D := (p.track.band z hb).2
    have hy := (le_abs_self _).trans_lt ((height_le_norm p.m o z).trans_lt hu)
    refine Or.inl (p.in_ends ho (Or.inl (outerPiece_of_rect hp ?_ ?_ hn)))
    · linarith only [hw,he,p.pos]
    exact abs_lt.mpr ⟨by linarith only [hr,p.pos],by linarith only [hy]⟩
  have hh : p.ρ/2 ≤ |side p.m z| := by
    by_contra! hn
    have hv : p.L < ‖z‖ := (p.track.band z hb).1
    apply hj (p.in_joint ho (Or.inr ⟨hn,hr.1,?_,hr.2⟩))
    rw [height_sq]
    exact (sq_lt_sq₀ (by linarith only [p.lower]) (norm_nonneg _)).mpr hv
  rcases hh.eq_or_lt with hh|hh
  · have hu : ‖z‖ < p.D := (p.track.band z hb).2
    exact Or.inr (half_mem_portSeam (by linarith only [hu,p.upper]) hh.symm)
  exact Or.inl (p.in_ends ho (Or.inr
    ⟨hh.trans_eq he,by linarith only [he,hw,p.pos],hr.1⟩))

theorem cut_ends (i : Bool) :
    thickening (2*p.rail.δ) (p.rail.cut i) ⊆ p.rail.ends i := by
  intro w hw
  obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hw
  obtain ⟨hb,_,_,he,hx,o,ho,hr⟩ := p.keep_shape hz.1
  change dist w z < 2*p.δ at hd
  have hf : 5*p.ρ/4 ≤ orient i (side p.m z) := hz.2
  have hl : p.ρ < orient i (side p.m w) := by
    have hh : orient i (side p.m z) - orient i (side p.m w) ≤ dist z w :=
      p.rail.coord_le i z w
    linarith only [hh,hf,dist_comm w z,hd,p.thin,p.pos]
  have hu : orient i (side p.m w) < 2*p.ρ := by
    have hh : orient i (side p.m w) - orient i (side p.m z) ≤ dist w z :=
      p.rail.coord_le i w z
    linarith only [hh,hx,he,hd,p.thin,p.pos]
  have hey := abs_lt.mp ((height_dist p.m o w z).trans_lt hd)
  apply p.in_ends ho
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
  have ht := abs_lt.mp (p.inner_height hb hx hr)
  exact Or.inr ⟨by linarith only [hl,p.pos],hu,
    abs_lt.mpr ⟨by linarith only [ht.1,hey.1,p.thin,p.pos],
      by linarith only [ht.2,hey.2,p.thin,p.pos]⟩⟩

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
