module

public import UniqueCFT.Geometry.Crown.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Horizontal and tangent coordinates at the two fixed endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown

open Set Metric

theorem axis_neg (j : Bool) (x : ℝ) : axis (!j) x = -axis j x := by
  cases j <;> simp [axis]

theorem axis_axis (j : Bool) (x : ℝ) : axis j (axis j x) = x := by
  cases j <;> simp [axis]

theorem axis_sub (j : Bool) (x y : ℝ) : axis j (x-y) = axis j x - axis j y := by
  cases j <;> simp [axis, neg_sub]
  ring

theorem axis_abs (j : Bool) (x : ℝ) : |axis j x| = |x| := by
  cases j <;> simp [axis]

theorem axis_le (j : Bool) (x : ℝ) : axis j x ≤ |x| :=
  (le_abs_self _).trans_eq (axis_abs _ _)

theorem axis_pos {j : Bool} {x : ℝ} (h : 0 < axis j x) : axis j x = |x| :=
  (abs_of_pos h).symm.trans (axis_abs _ _)

theorem axis_choice (x : ℝ) : ∃ j, axis j x = |x| := by
  rcases le_total 0 x with h|h
  · exact ⟨true,(abs_of_nonneg h).symm⟩
  · exact ⟨false,(abs_of_nonpos h).symm⟩

theorem re_dist (z w : ℂ) : |z.re-w.re| ≤ dist z w := by
  rw [dist_eq_norm, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem im_dist (z w : ℂ) : |z.im-w.im| ≤ dist z w := by
  rw [dist_eq_norm, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

namespace Layout

variable (g : Layout) (j : Bool) (z w : ℂ)

theorem d_pos : 0 < g.d := by linarith only [g.thin,g.positive]
theorem X_pos : 0 < g.X := by linarith only [g.wide,g.d_pos]
theorem c_pos : 0 < g.c := by linarith only [g.cosine]
theorem sd : g.s*g.d ≤ g.d/16 := by
  linarith only [mul_le_mul_of_nonneg_right g.small g.d_pos.le]

theorem offset_dist : |g.offset j z - g.offset j w| ≤ dist z w := by
  rw [offset,offset,sub_sub_sub_cancel_right,← axis_sub,axis_abs]
  exact re_dist _ _

theorem offset_abs : |g.offset j z + g.X| = |z.re| := by
  rw [offset,sub_add_cancel,axis_abs]

theorem offset_abs_of_pos (h : 0 < axis j z.re) :
    g.offset j z = |z.re| - g.X := by rw [offset,axis_pos h]

theorem offset_eq : g.offset j z = g.c * g.along j z + g.s * g.above j z := by
  rw [along,above]
  linear_combination -(g.offset j z) * g.unit

theorem im_eq : z.im = g.c * g.above j z - g.s * g.along j z := by
  rw [along,above]
  linear_combination -z.im * g.unit

theorem coordinates_sq :
    g.along j z^2 + g.above j z^2 = g.offset j z^2 + z.im^2 := by
  rw [along,above]
  linear_combination (g.offset j z^2 + z.im^2) * g.unit

theorem above_dist : |g.above j z - g.above j w| ≤ dist z w := by
  have he : (g.along j z - g.along j w)^2 + (g.above j z - g.above j w)^2 =
      (g.offset j z - g.offset j w)^2 + (z.im - w.im)^2 := by
    simp only [above,along]
    linear_combination ((g.offset j z-g.offset j w)^2 + (z.im-w.im)^2) * g.unit
  have hd : dist z w ^ 2 = (g.offset j z - g.offset j w)^2 + (z.im-w.im)^2 := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      offset,offset,sub_sub_sub_cancel_right, ← axis_sub, ← sq_abs (axis j _),axis_abs,sq_abs]
    ring
  apply le_of_sq_le_sq _ dist_nonneg
  rw [sq_abs, hd, ← he]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem dist_center_sq :
    dist z (g.center j)^2 = g.along j z^2 + (g.above j z + g.d)^2 := by
  have he : (z.re - (g.center j).re)^2 = (g.offset j z + g.s*g.d)^2 := by
    rw [← sq_abs, ← axis_abs j, axis_sub, center, axis_axis, sq_abs, offset]
    ring
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    ← sq, ← sq,he,add_sq (g.above j z),← add_assoc,← add_assoc,
    g.coordinates_sq,above]
  change _ + (z.im - -g.c*g.d)^2 = _
  linear_combination g.d^2 * g.unit

end Layout
end UniqueCFT.Geometry.Crown
end
