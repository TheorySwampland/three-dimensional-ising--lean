module

public import UniqueCFT.Entropy.Loop.Fillet.Boundary
public import UniqueCFT.Entropy.Loop.Fillet.Section
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every point of the rotated boundary is the image of a point on one
of the original shoulders. The arcs include both limiting endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Real Set

variable {s u β x : ℝ}

private theorem arc_parameter (hb : β ∈ Ioc 0 (1/2:ℝ)) (hx : x ∈ Icc 0 (s*sin β)) :
    ∃ θ ∈ Icc 0 β, s*sin (β-θ) = x := by
  have h : x ∈ Icc (s * sin 0) (s * sin β) := by simpa only [sin_zero,mul_zero] using hx
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb.1.le
    (continuous_const.mul continuous_sin).continuousOn h
  exact ⟨β-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,by rw [sub_sub_cancel]; exact he⟩

theorem exists_boundary (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ)) (x : ℝ) :
    ∃ z : ℂ, intercept s u β z.im = z.re ∧ move u β z = Complex.mk x (height s u β x) := by
  have hp := axis_angle_sin hb
  rcases lt_or_ge x (-((s+u)*sin β)) with hx|hx
  · let w := -(s+u)*sin β - x
    have hw : 0 < w := by unfold w; linarith only [hx]
    let y := rise s β + w*sin β
    have hy : rise s β < y := lt_add_of_pos_right _ (mul_pos hw hp)
    refine ⟨_,intercept_negative hs hu β ((rise_nonneg hs.le β).trans hy.le),?_⟩
    rw [move_tail_height hs hb hy]
    have he : -(s+u)*sin β - (y-rise s β)/sin β = x := by
      rw [show y-rise s β = w*sin β from add_sub_cancel_left _ _,mul_div_cancel_right₀ _ hp.ne']
      unfold w
      ring
    rw [he]
  rcases le_or_gt x (-(u*sin β)) with hl|hl
  · obtain ⟨θ,hθ,he⟩ := arc_parameter hb (show x+(s+u)*sin β ∈ Icc 0 (s*sin β) from
      ⟨by linarith only [hx],by linarith only [hl]⟩)
    refine ⟨_,intercept_negative hs hu β (rise_nonneg hs.le θ),?_⟩
    rw [move_arc_height hs hb hθ,he,add_sub_cancel_right]
  rcases le_or_gt x 0 with hr|hr
  · obtain ⟨θ,hθ,he⟩ := arc_parameter hb (show -x ∈ Icc 0 (u*sin β) from
      ⟨neg_nonneg.mpr hr,by linarith only [hl]⟩)
    refine ⟨_,intercept_point s u β (rise_nonneg hu.le θ),?_⟩
    rw [move_right_arc_height hs hu hb hθ,neg_mul,he,neg_neg]
  let y := rise u β + x*sin β
  have hy : rise u β < y := lt_add_of_pos_right _ (mul_pos hr hp)
  refine ⟨_,intercept_point s u β ((rise_nonneg hu.le β).trans hy.le),?_⟩
  rw [move_right_tail_height hs hu hb hy,
    show y-rise u β = x*sin β from add_sub_cancel_left _ _,mul_div_cancel_right₀ _ hp.ne']

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
