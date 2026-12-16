module

public import UniqueCFT.Lattice.Loop.Splice.Tip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Within a fixed strip about the folded line, the original exterior
wings coincide with the two open circular tips. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart

namespace Guard

variable {g : Bend} {r b L : ℝ} {z : ℂ} (h : Guard g r b)
include h

theorem tip_actual (hl : 4*r ≤ L) (i : Bool) :
    tip g r i \ closedBall 0 r ⊆ if i then tail g r b L else head g r b := by
  intro z hz
  obtain ⟨hx,hl',hu⟩ := tip_bounds hz.1
  obtain ⟨ht,hk⟩ := h.tip_height hz
  cases i
  · have hp : 0 < z.re := hz.1.1
    refine ⟨⟨ht,hk,?_⟩,hu,.inr hz.1.2.2.2⟩
    have hm : 2*z.re ≤ b*r := by
      linarith only [(abs_lt.mp hx).2,g.radius,g.narrow,h.aperture]
    have hw := mul_neg_of_neg_of_pos (sub_neg.mpr hu) ((half_pos h.reserve.pos).trans hl')
    rw [height,Complex.normSq_apply] at ht
    rw [gap]
    linarith only [ht,hw,mul_le_mul_of_nonneg_right hm hp.le,sq_nonneg z.im,
      sq_nonneg (r-z.im)]
  have hp : z.re < 0 := neg_pos.mp hz.1.1
  have hn := h.tip_norm hz.1
  refine ⟨⟨ht,hk,?_,by linarith only [hn,hl,h.reserve.pos]⟩,
    Or.inr (Or.inl ⟨hp,hz.1.2.2.2⟩)⟩
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (mul_nonpos_of_nonneg_of_nonpos h.size.le
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos h.reserve.pos).le hp.le))) (gap_pos ht)

theorem actual_tip (L : ℝ) (i : Bool)
    (hz : z ∈ if i then tail g r b L else head g r b) (hx : |line r z| < g.d/64) :
    z ∈ tip g r i := by
  cases i
  · change z ∈ head g r b at hz
    obtain ⟨hp,hx',hy,_⟩ := h.head_size hz
    have he : line r z = z.re := by
      rw [line,min_eq_left (show z.re ≤ z.im by linarith only [hx',hy,h.reserve.pos]),
        min_eq_left (by linarith only [h.head_norm hz,hx',h.reserve.pos])]
    rw [he,abs_of_pos hp] at hx
    exact ⟨hp,by change z.re < _; linarith only [hx,g.radius],hy,
      hz.2.2.resolve_left (by linarith only [hx,g.radius])⟩
  change z ∈ tail g r b L at hz
  obtain ⟨hxy,hn⟩ := lt_min_iff.mp (abs_lt.mp hx).1
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hxy
  have hc : z.re < 0 ∧ z ∈ cap r g.T := by
    rcases hz.2 with hh|hh|hh|hh
    · linarith only [ha,hh,g.radius]
    · exact hh
    · linarith only [hb,hh,h.thickness,g.radius]
    linarith only [hn,hh,h.thickness,g.radius]
  have hh := hz.1.1
  rw [height_norm,sub_pos,sq_lt_sq₀ h.reserve.pos.le (norm_nonneg _)] at hh
  have hy : r/2 < z.im := by
    have he := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_neg hc.1] at he
    rcases le_or_gt 0 z.im with hu|hu
    · rw [abs_of_nonneg hu] at he
      linarith only [ha,he,hh,h.thickness,g.radius]
    rw [abs_of_neg hu] at he
    linarith only [ha,hb,he,hh,h.thickness,g.radius]
  exact ⟨neg_pos.mpr hc.1,by change -z.re < _; linarith only [ha,g.radius],hy,hc.2⟩

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end
