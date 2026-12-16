module

public import UniqueCFT.Entropy.Loop.Fillet.TangentRay
public import UniqueCFT.Entropy.Loop.Fillet.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Images of the two circular arcs and their tangent rays, including
the common point and both joins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Real Set

variable {s u β y φ : ℝ}

theorem move_arc_height (hs : 0 < s) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (ht : φ ∈ Icc 0 β) (u : ℝ) :
    move u β (-point s β (rise s φ)) = Complex.mk (s*sin (β-φ) - (s+u)*sin β)
      (height s u β (s*sin (β-φ) - (s+u)*sin β)) := by
  rw [move_arc hs hb ht,height_arc hs ⟨hb.1.le,hb.2⟩
    (show β-φ ∈ Icc 0 β from ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩),rise]

theorem move_tail_height (_hs : 0 < s) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hy : rise s β < y) (u : ℝ) :
    move u β (-point s β y) = Complex.mk (-(s+u)*sin β - (y-rise s β)/sin β)
      (height s u β (-(s+u)*sin β - (y-rise s β)/sin β)) := by
  have hx : -(s+u)*sin β - (y-rise s β)/sin β ≤ -((s+u)*sin β) := by
    rw [neg_mul]
    exact sub_le_self _ (div_nonneg (sub_nonneg.mpr hy.le) (axis_angle_sin hb).le)
  rw [move_tail s hb hy,height_left hx]

theorem move_right_arc_height (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (ht : φ ∈ Icc 0 β) :
    move u β (point u β (rise u φ)) = Complex.mk (-u*sin (β-φ))
      (height s u β (-u*sin (β-φ))) := by
  have ht' : β - φ ∈ Icc 0 β := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have he : β-φ ∈ Icc 0 (1/2:ℝ) := ⟨ht'.1,ht'.2.trans hb.2⟩
  have hc : 0 ≤ cos (β-φ) := (by norm_num : (0:ℝ) ≤ 1/2).trans (cos_lower he)
  have hl := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans ht'.1) (axis_angle_small hb).le ht'.2
  have hn := neg_le_neg (mul_le_mul_of_nonneg_left hl hu.le)
  have h₀ := neg_nonpos.mpr (mul_nonneg hu.le (angle_sin he))
  rw [move_arc_right hu hb ht,neg_mul,height_right hs hu ⟨hb.1.le,(axis_angle_small hb).le⟩ hn,
    fixedHeight,ite_eq_left h₀,neg_neg,drop_sin hu hc,rise]

theorem move_right_tail_height (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hy : rise u β < y) :
    move u β (point u β y) = Complex.mk ((y-rise u β)/sin β)
      (height s u β ((y-rise u β)/sin β)) := by
  have hv := div_pos (sub_pos.mpr hy) (axis_angle_sin hb)
  have hh := (neg_nonpos.mpr (mul_pos hu (axis_angle_sin hb)).le).trans hv.le
  apply Complex.ext
  · rw [move_re,across_tail u hb hy]
    dsimp only
    ring
  · rw [move_im,upward_tail u hb hy,neg_add_cancel]
    dsimp only
    rw [height_right hs hu ⟨hb.1.le,(axis_angle_small hb).le⟩ hh,fixedHeight,ite_eq_right hv.not_ge]

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
