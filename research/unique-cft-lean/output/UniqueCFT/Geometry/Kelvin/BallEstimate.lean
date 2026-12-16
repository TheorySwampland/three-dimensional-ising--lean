module

public import UniqueCFT.Geometry.Kelvin.BallAt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The gap to either tangent ball controls a perturbed level by a
quadratic inequality with the same radius at all base points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin.BallAt

open Set Metric

variable {U : Set ℂ} {p n x y : ℂ} {a d m : ℝ}

private theorem quadratic_cost (ha : 0 < a) {k : ℝ} (hk : a ≤ 2*k) (v : ℂ) :
    ‖v‖^2 ≤ 2*k * (1/a * ‖v‖^2) := by
  have he : a * (1/a * ‖v‖^2) = ‖v‖^2 := by
    rw [←mul_assoc,mul_one_div,div_self ha.ne',one_mul]
  exact he.symm.le.trans (mul_le_mul_of_nonneg_right hk
    (mul_nonneg (div_nonneg zero_le_one ha.le) (sq_nonneg _)))

theorem upper (h : BallAt U p n a) (ha : 0 < a) (hx : x = p + d • n)
    (hd : d ≤ a/2) (hm : m ≤ a) (hy : a ≤ dist y (p+a • n) + m) :
    dot n (y-x) ≤ m-d + 1/a * ‖y-x‖^2 := by
  have hu := pow_le_pow_left₀ (sub_nonneg.mpr hm) (sub_le_iff_le_add.mpr hy) 2
  have hz : y - (p+a • n) = y-x + (d-a) • n := by rw [hx]; module
  rw [dist_eq_norm,hz,norm_add_normal_sq h.unit] at hu
  apply le_of_mul_le_mul_left _ (show 0 < 2*(a-d) by linarith only [ha,hd])
  linarith only [hu,sq_nonneg (m-d),
    quadratic_cost ha (show a ≤ 2*(a-d) by linarith only [hd]) (y-x)]

theorem lower (h : BallAt U p n a) (ha : 0 < a) (hx : x = p + d • n)
    (hd : 0 ≤ d) (hm : 0 ≤ m) (hy : a + m ≤ dist y (p-a • n)) :
    m-d - 1/a * ‖y-x‖^2 ≤ dot n (y-x) := by
  have hu := pow_le_pow_left₀ (add_nonneg ha.le hm) hy 2
  have hz : y - (p-a • n) = y-x + (d+a) • n := by rw [hx]; module
  rw [dist_eq_norm,hz,norm_add_normal_sq h.unit] at hu
  apply le_of_mul_le_mul_left _ (show 0 < 2*(a+d) by linarith only [ha,hd])
  linarith only [hu,sq_nonneg (m-d),
    quadratic_cost ha (show a ≤ 2*(a+d) by linarith only [ha,hd]) (y-x)]

theorem lower_zero (h : BallAt U p n a) (ha : 0 < a) (hy : y ∉ U) :
    -(1/a * ‖y-p‖^2) ≤ dot n (y-p) := by
  have he : a ≤ dist y (p-a • n) := le_of_not_gt fun hd => hy (h.inside (mem_ball.mpr hd))
  simpa only [sub_zero,zero_sub] using h.lower (x := p) (d := 0) (m := 0) ha
    (by rw [zero_smul,add_zero]) le_rfl le_rfl (by rwa [add_zero])

end UniqueCFT.Geometry.Kelvin.BallAt
end
