module

public import UniqueCFT.Lattice.Loop.ContactFlex
import Mathlib.Tactic.Linarith

/-! The retained part is still in the tightened arms when both
transverse levels move. The guard may extend to seven quarters of the
radius, strictly below the trimmed opening. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Curve

variable (p : Board) {a b c : ℝ} {z : ℂ} {o i : Bool}

theorem trim_shape (h : (p.trimmed c).Bend a b) (hbc : b < c)
    (hz : z ∈ (p.trimmed c).wing i) (hx : (p.trimmed c).coord i z ≤ b) :
    z ∈ p.E ∧ z ∉ p.rail.joint ∧ 0 < orient i (side p.m z) ∧
    |side p.m z| = orient i (side p.m z) ∧ |side p.m z| ≤ 7*p.ρ/4 ∧
    ∃ o, p.active o ∧ (p.D-3*p.ρ/2 < height p.m o z ∨ p.innerBand o z) := by
  have hp : 0 < orient i (side p.m z) := hz.2.2
  have he : |side p.m z| = orient i (side p.m z) :=
    (abs_orient i _).symm.trans (abs_of_pos hp)
  have ht : |side p.m z| ≤ b := he.trans_le hx
  have hw : |side p.m z| ≤ 7*p.ρ/4 := ht.trans h.high
  have hu : |side p.m z| < 2*p.ρ := by linarith only [hw,p.pos]
  have hb : z ∈ p.E \ p.hole := by
    rcases hz.1 with hh|hh
    · rcases hh with hh|hh
      · exact (hu.not_ge ((p.first z hh).1.trans (le_abs_self _))).elim
      exfalso
      linarith only [(abs_lt.mp hu).1,(p.second z hh).1]
    exact ⟨hh.1,fun hn => hh.2 ⟨hn,ht.trans_lt hbc⟩⟩
  have hr : p.retained z := by_contra fun hn => hb.2 ⟨hb.1,hu,hn⟩
  obtain ⟨o,ho,hx'⟩ := hr
  refine ⟨hb.1,hz.2.1,hp,he,hw,o,ho,?_⟩
  rcases hx' with hx'|hx'|hx'
  · exact Or.inl hx'
  · exact (hz.2.1 (p.in_joint ho (Or.inl hx'))).elim
  exact Or.inr hx'

theorem trim_height (hz : z ∈ p.E) (hx : |side p.m z| ≤ 7*p.ρ/4) (hi : p.innerBand o z) :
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

theorem trim_keep (h : (p.trimmed c).Bend a b) (hbc : b < c) (i : Bool) :
    ((p.trimmed c).flex h).keep i ⊆ p.tightRail.ends i ∪ p.rail.seam := by
  rw [LineCut.flex_keep]
  intro z hz
  obtain ⟨hb,hj,hp,he,hw,o,ho,hr⟩ := p.trim_shape h hbc hz.1 hz.2
  rcases hr with hr|hr
  · have hn : p.ρ ≤ ‖outerFrame p.m p.D p.ρ o z‖ := by
      apply le_of_not_gt
      intro hu
      exact hj (p.in_joint ho (Or.inl (by rw [outerBase,mem_preimage,mem_ball,dist_zero_right]; exact hu)))
    rcases hn.eq_or_lt with hn|hn
    · exact Or.inr (rim_mem_portSeam hn.symm)
    have hu : ‖z‖ < p.D := (p.track.band z hb).2
    have hy := (le_abs_self _).trans_lt ((height_le_norm p.m o z).trans_lt hu)
    refine Or.inl (p.tight_end ho (Or.inl (outerPiece_of_rect hp ?_ ?_ hn)))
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
  exact Or.inl (p.tight_end ho (Or.inr (p.inner_tight hb hr
    ⟨hh.trans_eq he,by linarith only [he,hw,p.pos],hr.1⟩)))

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
