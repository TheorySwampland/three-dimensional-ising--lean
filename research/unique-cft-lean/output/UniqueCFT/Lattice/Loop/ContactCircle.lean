module

public import UniqueCFT.Lattice.Loop.ContactStrip
import Mathlib.Tactic.Linarith

/-!
Uniform margins for both rounds of the cuts. A circle lies well above
the bottom of the bridge near the axis and strictly below its supporting
line on the transverse cuts.
-/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

variable {x y r D : ℝ}

theorem near_arc (hr : 0 < r) (hD : 8*r ≤ D) (hy : 0 ≤ y) (hx : |x| ≤ 2*r)
    (h : D^2 ≤ x^2+y^2) : D-r < y := by
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hx'
  by_contra! he
  linarith only [pow_le_pow_left₀ hy he 2,h,hx',mul_le_mul_of_nonneg_right hD hr.le,
    sq_pos_of_pos hr]

theorem away_apex (hr : 0 < r) (hD : 8*r ≤ D) (hu : D ≤ 20) (hx : r ≤ |x|)
    (h : x^2+y^2 ≤ D^2) : y+r^2/200 < D := by
  have hx' := pow_le_pow_left₀ hr.le hx 2
  rw [sq_abs] at hx'
  have he : 0 ≤ D - r^2/200 := by
    linarith only [hD,hr,mul_le_mul_of_nonneg_right (hD.trans hu) hr.le]
  by_contra! ha
  have hb : D - r^2/200 ≤ y := by linarith only [ha]
  linarith only [pow_le_pow_left₀ he hb 2,h,hx',mul_le_mul_of_nonneg_right hu (sq_nonneg r),
    sq_nonneg (r^2),sq_pos_of_pos hr]

theorem away_apex_two (hr : 0 < r) (hD : 8*r ≤ D) (hu : D ≤ 20) (hx : r ≤ |x|)
    (h : x^2+y^2 ≤ D^2) : y+2*(r^2/200) < D := by
  have hx' := pow_le_pow_left₀ hr.le hx 2
  rw [sq_abs] at hx'
  have he : 0 ≤ D - 2*(r^2/200) := by
    linarith only [hD,hr,mul_le_mul_of_nonneg_right (hD.trans hu) hr.le]
  by_contra! ha
  have hb : D - 2*(r^2/200) ≤ y := by linarith only [ha]
  linarith only [pow_le_pow_left₀ he hb 2,h,hx',mul_le_mul_of_nonneg_right hu (sq_nonneg r),
    sq_nonneg (r^2),sq_pos_of_pos hr]

theorem cut_price_small (hr : 0 < r) (hu : r ≤ 1) : 32 * (r^2/200) ≤ r := by
  linarith only [mul_le_mul_of_nonneg_right hu hr.le,hr]

end UniqueCFT.Entropy.Sweep.ArcLoop
