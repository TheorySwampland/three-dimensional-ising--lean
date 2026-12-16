module

public import UniqueCFT.Geometry.Pulse.NotchBox
public import UniqueCFT.Geometry.Pulse.SliceTilt
import Mathlib.Tactic.Linarith

/-! A horizontal rectangle separates two low openings before and after
a boost. Their causal shadows stay strictly on the prescribed side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Metric

/-- Uniform clearance between the sides of the rectangle and both
roof supports. No regularity of the profiles is needed. -/
structure Anchor (u v D δ : ℝ) (f g : Profile) : Prop where
  pos : 0 < δ
  width : u + 2*δ < v
  depth : 2*δ < D
  inner : ∀ x, 0 < f x → x ∈ Icc (u+δ) (v-δ)
  outer : ∀ x, 0 < g x → x ≤ u-δ ∨ v+δ ≤ x
  low : ∀ x, f x ≤ δ/2
  bounded : ∃ M : ℝ, ∀ x, g x ≤ M
  margin : ∃ ε : ℝ, 0 < ε ∧ ∀ x, 0 < g x → ∀ z ∈ closure (rectangle u v D),
    ε ≤ Slice.square (0,x,g x) (plane z)

namespace Anchor

variable {u v D δ t : ℝ} {f g : Profile} {z y : ℂ} (h : Anchor u v D δ f g)

theorem coordinates (ht : 0 < t) (ht' : t < 1) (hz : 0 ≤ z.im)
    (hy : z.im ≤ t*(δ/2)) :
    0 ≤ t*z.im ∧ t*z.im ≤ z.im/t ∧ z.im/t ≤ δ/2 := by
  have h₁ := mul_le_of_le_one_left hz ht'.le
  have h₂ := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hz ht'.le)
  exact ⟨mul_nonneg ht.le hz, h₁.trans h₂, (div_le_iff₀ ht).mpr (by rwa [mul_comm])⟩

theorem footprint (ht : 0 < t) (ht' : t < 1) (hz : 0 < z.im)
    (hy : z.im ≤ t*(δ/2)) (hw : y ∈ shadow (tilt ht 0 (plane z))) :
    |y.re - z.re| ≤ δ/4 ∧ 0 < y.im ∧ y.im ≤ δ/2 := by
  obtain ⟨_,h₁,h₂⟩ := coordinates ht ht' hz.le hy
  have h₀ := mul_pos ht hz
  rw [shadow,mem_closedBall,dist_eq_norm] at hw
  have hx := (Complex.abs_re_le_norm _).trans hw
  have hv := (Complex.abs_im_le_norm _).trans hw
  simp only [Complex.sub_re,Complex.sub_im,position,time,tilt_apply,plane,add_zero,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₁) zero_le_two)] at hx hv
  exact ⟨by linarith only [hx,h₂,h₀],by linarith only [(abs_le.mp hv).1,h₀],
    by linarith only [(abs_le.mp hv).2,h₂]⟩

include h

theorem length_pos : u < v := by linarith only [h.width,h.pos]
theorem depth_pos : 0 < D := by linarith only [h.depth,h.pos]

theorem inside (ht : 0 < t) (ht' : t < 1) (hz : 0 < z.im)
    (hy : z.im ≤ t*f z.re) : tilt ht 0 (plane z) ∈ develop (rectangle u v D) := by
  obtain ⟨hl,hr⟩ := h.inner _ (pos_of_mul_pos_right (hz.trans_le hy) ht.le)
  intro y hw
  obtain ⟨hx,h₀,h₁⟩ := footprint ht ht' hz
    (hy.trans (mul_le_mul_of_nonneg_left (h.low _) ht.le)) hw
  exact ⟨⟨by linarith only [hl,(abs_le.mp hx).1,h.pos],
    by linarith only [hr,(abs_le.mp hx).2,h.pos]⟩,h₀,by linarith only [h₁,h.pos,h.depth]⟩

theorem outer_gap {x : ℝ} (hx : 0 < g x) (hy : y ∈ closure (rectangle u v D)) :
    δ^2 ≤ (x-y.re)^2 := by
  rw [closure_rectangle h.length_pos h.depth_pos] at hy
  rw [← sq_abs (x-y.re)]
  apply pow_le_pow_left₀ h.pos.le
  rcases h.outer x hx with hl|hr
  · linarith only [hl,hy.1.1,neg_le_abs (x-y.re)]
  · linarith only [hr,hy.1.2,le_abs_self (x-y.re)]

theorem outer_margin :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : ℝ) (ht : 0 < t), t < 1 →
    ∀ z : ℂ, 0 < z.im → z.im ≤ t*g z.re → ∀ y ∈ closure (rectangle u v D),
      ε ≤ Slice.square (tilt ht 0 (plane z)) (plane y) := by
  obtain ⟨ε,he,hs⟩ := h.margin
  refine ⟨min ε (δ^2),lt_min he (sq_pos_of_pos h.pos),fun t ht ht' z hz hy y hw => ?_⟩
  have hg := pos_of_mul_pos_right (hz.trans_le hy) ht.le
  have hv := (div_le_iff₀ ht).mpr (by rwa [mul_comm] : z.im ≤ g z.re*t)
  have hx := h.outer_gap hg hw
  have ha := hs z.re hg y hw
  rw [closure_rectangle h.length_pos h.depth_pos] at hw
  simp only [Slice.square,tilt_apply,plane,add_zero] at ha ⊢
  rcases le_total y.im (z.im/t) with hu|hu
  · refine (min_le_left ..).trans (ha.trans ?_)
    linarith only [mul_nonneg (mul_pos ht hz).le (sub_nonneg.mpr hu),
      mul_nonneg hw.2.1 (sub_nonneg.mpr hv)]
  have hq : t*z.im ≤ z.im/t :=
    (mul_le_of_le_one_left hz.le ht'.le).trans
      ((le_div_iff₀ ht).mpr (mul_le_of_le_one_right hz.le ht'.le))
  exact (min_le_right ..).trans (hx.trans (le_add_of_nonneg_left
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hq.trans hu)) (sub_nonpos.mpr hu))))

theorem outside (ht : 0 < t) (ht' : t < 1) (hz : 0 < z.im)
    (hy : z.im ≤ t*g z.re) :
    tilt ht 0 (plane z) ∈ develop (closure (rectangle u v D))ᶜ := by
  intro y hw hm
  obtain ⟨_,he,hs⟩ := h.outer_margin
  exact mem_shadow.mp hw (he.trans_le (hs t ht ht' _ hz hy _ hm))

theorem reflected_outside (ht : 0 < t) (_ht' : t < 1) (hz : 0 < z.im)
    (_hy : z.im ≤ t*g z.re) :
    reflect (tilt ht 0 (plane z)) ∈ develop (closure (rectangle u v D))ᶜ := by
  intro y hw hm
  rw [closure_rectangle h.length_pos h.depth_pos] at hm
  apply mem_shadow.mp hw
  simp only [spacelike,reflect,tilt_apply,plane,add_zero]
  exact add_pos_of_pos_of_nonneg
    (mul_pos_of_neg_of_neg (sub_neg.mpr ((neg_neg_of_pos (mul_pos ht hz)).trans_le hm.2.1))
      (sub_neg.mpr ((neg_neg_of_pos (div_pos hz ht)).trans_le hm.2.1))) (sq_nonneg _)

end Anchor
end UniqueCFT.Geometry.Pulse
end
