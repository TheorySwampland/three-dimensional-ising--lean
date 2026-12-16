module

public import UniqueCFT.Entropy.Loop.Anchor.Coordinate
public import UniqueCFT.Entropy.Loop.Fillet.TangentRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the common part of the two shoulders the tangent rays do
not affect membership. The change of side is the switch of the two
circle clocks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open Set Real MeasureTheory Shoulder Shoulder.Fillet

variable {r β x y : ℝ} {w : ℂ}

theorem arc_section (hr : 0 < r) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hx : 0 ≤ x) (hx' : x < r*sin β) (hy : 0 ≤ y) (hy' : y < r) :
    (x < abscissa r β y ↔ x^2+y^2 < 2*r*y) ∧
    (abscissa r β y < x ↔ 2*r*y < x^2+y^2) ∧ 0 ≤ abscissa r β y := by
  have hs : 0 ≤ y*(2*r-y) := mul_nonneg hy (by linarith only [hy',hr])
  rw [abscissa,reach]
  split
  · rw [Real.lt_sqrt hx,Real.sqrt_lt hs hx]
    exact ⟨by constructor <;> intro h <;> linarith only [h],
      by constructor <;> intro h <;> linarith only [h],sqrt_nonneg _⟩
  next h =>
    have hh : rise r β < y := by
      apply lt_of_not_ge
      intro he
      exact h (he.trans ((rise_tangent r hb).trans_le
        (mul_le_mul_of_nonneg_right (sub_le_sub_left he _) (sq_nonneg _))))
    have hu : rise r β * (2*r-rise r β) = (r*sin β)^2 := by
      rw [rise,mul_pow,sin_sq]
      ring
    have hl : x^2 < y*(2*r-y) := by
      refine (pow_lt_pow_left₀ hx' hx (by decide : (2:ℕ) ≠ 0)).trans ?_
      rw [← hu]
      linarith only [mul_pos (sub_pos.mpr hh)
        (show 0 < 2*r - y - rise r β by linarith only [hh,hy'])]
    have hm : x < tangent (2*r-y) (tan (β/2)) y :=
      ((lt_sqrt hx).mpr hl).trans_le
        (circle_le_tangent (by linarith only [hr,hy']) (tan_half_pos hb) hy)
    exact ⟨iff_of_true hm (by linarith only [hl]),
      iff_of_false hm.not_gt (by linarith only [hl]),hx.trans hm.le⟩

theorem left_test {u : ℝ} (hr : 0 < r) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hx : w.re < 0) (hx' : -w.re < r*sin β) (hy : |w.im| < r) (hy' : |w.im| < u) :
    w ∈ joint r β u β ↔ dist w (pole r) < r := by
  rcases lt_or_ge w.im 0 with h|h
  · have hv := (arc_section hr hb (neg_nonneg.mpr hx.le) hx' (neg_pos.mpr h).le
      (neg_lt.mpr (abs_lt.mp hy).1)).1
    have he : w ∈ joint r β u β ↔ -w.re < abscissa r β (-w.im) := by
      simp only [joint,left,added,mem_union,mem_ofPred_eq,h,h.not_ge,true_and,false_and,or_false,
        neg_lt]
    rw [he,hv,←sq_lt_sq₀ dist_nonneg hr.le]
    constructor <;> intro he <;> linarith only [he,pole_dist w r]
  have hn := (arc_section hu hb le_rfl (mul_pos hu (axis_angle_sin hb)) h
    (abs_lt.mp hy').2).2.2
  exact iff_of_false (fun he => (hn.trans_lt ((he.resolve_left (fun hl => h.not_gt hl.1)).2)).not_ge hx.le)
    (fun he => h.not_gt (pole_below he).2.2)

theorem right_test {u : ℝ} (hr : 0 < r) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hx : 0 < w.re) (hx' : w.re < u*sin β) (hy : |w.im| < r) (hy' : |w.im| < u) :
    w ∈ joint r β u β ↔ u < dist (-w) (pole u) := by
  rcases lt_or_ge w.im 0 with h|h
  · have hn := (arc_section hr hb le_rfl (mul_pos hr (axis_angle_sin hb))
      (neg_pos.mpr h).le (neg_lt.mpr (abs_lt.mp hy).1)).2.2
    have he := pole_dist (-w) u
    rw [Complex.neg_im,Complex.neg_re] at he
    refine iff_of_true (Or.inl ⟨h,(neg_nonpos.mpr hn).trans_lt hx⟩) ?_
    rw [←sq_lt_sq₀ hu.le dist_nonneg]
    linarith only [he,sq_nonneg w.re,sq_nonneg w.im,mul_neg_of_pos_of_neg hu h]
  have hv := (arc_section hu hb hx.le hx' h (abs_lt.mp hy').2).2.1
  have he : w ∈ joint r β u β ↔ abscissa u β w.im < w.re := by
    simp only [joint,left,added,mem_union,mem_ofPred_eq,h,h.not_gt,true_and,false_and,false_or]
  have hd := pole_dist (-w) u
  rw [Complex.neg_im,Complex.neg_re] at hd
  rw [he,hv,←sq_lt_sq₀ hu.le dist_nonneg]
  constructor <;> intro ha <;> linarith only [ha,hd]

end UniqueCFT.Entropy.Sweep.Anchor
end
