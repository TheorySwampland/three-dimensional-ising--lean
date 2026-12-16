module

public import UniqueCFT.Geometry.Collar.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The projective frame maps the entire conditioning disk onto the
unit disk. It is regular up to the closed disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Chart

open Complex Metric Set

variable {r a b : ℝ} {z w : ℂ}

theorem mem_ball_iff (hr : 0 < r) : z ∈ ball (0 : ℂ) r ↔ height r z < 0 := by
  rw [mem_ball, dist_zero_right, height_norm,sub_neg, sq_lt_sq₀ (norm_nonneg _) hr.le]

theorem mem_closed_iff (hr : 0 < r) : z ∈ closedBall (0 : ℂ) r ↔ height r z ≤ 0 := by
  rw [mem_closedBall, dist_zero_right, height_norm, sub_nonpos, sq_le_sq₀ (norm_nonneg _) hr.le]

theorem den_ne (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hz : height r z ≤ 0) :
    den r a b z ≠ 0 := by
  intro he
  have hn : num r a b z ≠ 0 := by
    intro h
    apply determinant_ne hr ha hb
    exact (show A a b * D r a b - B r a b * C a b =
      A a b * den r a b z - num r a b z * C a b by unfold num den; ring).trans
        (by rw [h,he,mul_zero,zero_mul,sub_zero])
  have hp := radial r a b z
  rw [he,normSq_zero,sub_zero] at hp
  exact ((normSq_pos.mpr hn).trans_eq hp).not_ge
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)

theorem move_height (hd : den r a b z ≠ 0) :
    height 1 (move r a b z) = 4*a*b*height r z / normSq (den r a b z) := by
  rw [height,move,normSq_div,one_pow,div_sub_one (normSq_pos.mpr hd).ne',radial]

theorem image_disk (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    move r a b '' ball (0:ℂ) r = ball (0:ℂ) 1 := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hl := (mem_ball_iff hr).mp hz
    have hd := den_ne hr ha hb hl.le
    rw [mem_ball_iff one_pos,move_height hd]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hl) (normSq_pos.mpr hd)
  intro hw
  have hw' : normSq w - 1 < 0 := by
    simpa only [height,one_pow] using (mem_ball_iff one_pos).mp hw
  have hn : normSq (D r a b*w-B r a b) < r^2 * normSq (A a b-C a b*w) := by
    rw [← sub_neg,radial_inverse]
    exact mul_neg_of_pos_of_neg (by positivity) hw'
  have hd : A a b-C a b*w ≠ 0 := by
    intro h
    rw [h,normSq_zero,mul_zero] at hn
    exact hn.not_ge (normSq_nonneg _)
  let z := (D r a b*w-B r a b)/(A a b-C a b*w)
  have hz : height r z < 0 := by
    rw [height,sub_neg]
    exact (normSq_div _ _).trans_lt ((div_lt_iff₀ (normSq_pos.mpr hd)).mpr hn)
  refine ⟨z,(mem_ball_iff hr).mpr hz,?_⟩
  rw [move,div_eq_iff (den_ne hr ha hb hz.le)]
  have he : z * (A a b-C a b*w) = D r a b*w-B r a b := div_mul_cancel₀ _ hd
  calc
    _ = z * (A a b-C a b*w) + B r a b + z*C a b*w := by unfold num; ring
    _ = _ := by rw [he]; unfold den; ring

end UniqueCFT.Geometry.Collar.Chart
end
