module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalStrip
import Mathlib.Tactic.Linarith

/-! The transverse guards remain in the assigned arms even at the
nearest admissible level. The depth of a point at the guard exceeds
twice the margin by the circular inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric Curve

variable {p : Track} {B U V : Set ℂ} (h : Vertical p B U V)
    {q : ℝ} {z w : ℂ} {i j : Bool}

theorem rect (hq : 0 < q) (ht : 0 < orient i z.re) (hx : orient i z.re < 3*q)
    (hy : |rise p j z-q| < q) (hd : z ∉ (h.line q hq).joint) :
    z ∈ (h.line q hq).ends i ∪ (h.line q hq).seam := by
  rw [h.joint_eq hq] at hd
  have hm : q ≤ dist z (center p q j) := by
    apply le_of_not_gt
    intro he
    apply hd
    cases j
    · exact Or.inl he
    exact Or.inr he
  rcases hm.eq_or_lt with he|he
  · apply Or.inr
    cases j
    · exact Or.inl he.symm
    exact Or.inr he.symm
  have hu : go p q j z ∉ closedBall 0 q := by
    rwa [mem_closedBall,dist_zero_right,go_norm,not_le]
  have ha : z ∈ arm p q i j := by
    rw [arm,mem_preimage]
    cases i
    · refine ⟨strip_subset_tube _ _ _ ?_,hu⟩
      rw [mem_strip,go_re,go_im]
      exact ⟨hy,neg_lt_neg hx,neg_neg_of_pos ht⟩
    refine ⟨strip_subset_tube _ _ _ ?_,hu⟩
    rw [mem_strip,go_re,go_im]
    exact ⟨hy,ht,hx⟩
  rw [h.ends_eq]
  apply Or.inl
  cases j
  · exact Or.inl ha
  exact Or.inr ha

theorem retained (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024)
    (hz : z ∈ (h.line q hq).wing i) (hu : (h.line q hq).coord i z ≤ 7*q/4) :
    z ∈ (h.line q hq).ends i ∪ (h.line q hq).seam := by
  have he : |z.re| = (h.line q hq).coord i z :=
    (abs_orient i _).symm.trans (abs_of_pos hz.2.2)
  obtain ⟨j,hv,ht,_⟩ := h.close_side hq hl hs hz.1 hz.2.1
    (he.trans_le (by linarith only [hu,hq]))
  exact h.rect (j := j) hq hz.2.2 (hu.trans_lt (by linarith only [hq]))
    (abs_lt.mpr (by constructor <;> linarith only [hv,ht,hq])) hz.2.1

theorem rise_margin (hq : 0 < q) (hx : q ≤ |z.re|)
    (hp : z.re^2 + rise p j z^2 ≤ 2*p.s*rise p j z) :
    2*margin p q < rise p j z := by
  have hv := p.rad.trans_le p.upper
  have he : margin p q ≤ q^2/(128*p.s) := min_le_right _ _
  have ha := (le_div_iff₀ (mul_pos (by norm_num) hv)).mp he
  have hh := (sq_le_sq₀ hq.le (abs_nonneg _)).mpr hx
  rw [sq_abs] at hh
  apply lt_of_mul_lt_mul_left _ hv.le
  linarith only [ha,hh,hp,sq_nonneg (rise p j z),sq_pos_of_pos hq]

theorem buffer (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024)
    (hw : w ∈ (h.line q hq).wing i)
    (hb : 5*q/4 ≤ (h.line q hq).coord i w) (hu : (h.line q hq).coord i w ≤ 7*q/4)
    (hd : dist z w < 2*margin p q) :
    z ∈ (h.line q hq).ends i ∪ (h.line q hq).seam := by
  have he : |w.re| = (h.line q hq).coord i w :=
    (abs_orient i _).symm.trans (abs_of_pos hw.2.2)
  obtain ⟨j,_,ht,hp⟩ := h.close_side hq hl hs hw.1 hw.2.1
    (he.trans_le (by linarith only [hu,hq]))
  have hv := rise_margin hq (by linarith only [he,hb,hq] : q ≤ |w.re|) hp
  have hy := abs_lt.mp ((rise_lip p j z w).trans_lt hd)
  have hx : |orient i z.re - (h.line q hq).coord i w| < 2*margin p q := by
    change |orient i z.re - orient i w.re| < _
    rw [orient_dist]
    exact (re_lip z w).trans_lt hd
  have hm := margin_small p q
  have hx' : q < orient i z.re := by linarith only [hm,hb,(abs_lt.mp hx).1,hq]
  refine h.rect (j := j) hq (hq.trans hx') (by linarith only [hm,hu,(abs_lt.mp hx).2,hq])
    (abs_lt.mpr (by constructor <;> linarith only [hy.1,hy.2,ht,hv,hm,hq])) ?_
  rw [h.joint_eq]
  have hr : q < |z.re| := hx'.trans_le ((le_abs_self _).trans_eq (abs_orient i _))
  exact fun hj => hr.asymm (hj.elim (fun hz => (pad_strip hz).1) (fun hz => (pad_strip hz).1))

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
