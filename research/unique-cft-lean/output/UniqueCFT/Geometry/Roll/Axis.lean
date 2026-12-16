module

public import UniqueCFT.Geometry.Roll.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicitly orienting a short straight arm that separates an
entering root from one guard. The real coordinate is tilted according
to which side of the vertical diameter contains the root. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Collar.Band

def axis (δ : ℝ) (i : Bool) (z : ℂ) :=
  Complex.mk (if 0 ≤ z.re then 4*δ else -(4*δ)) (if i then 1 else -1)

variable {s r t η δ : ℝ} {z w : ℂ} {i : Bool}

theorem axis_re (δ : ℝ) (i : Bool) (z w : ℂ) :
    (axis δ i z * w).re = (axis δ i z).re * w.re - side i w := by
  rw [Complex.mul_re]
  cases i <;> simp [side, axis]

theorem axis_at (δ : ℝ) (i : Bool) (z : ℂ) :
    (axis δ i z * z).re = 4*δ*|z.re| - side i z := by
  rw [axis_re]
  by_cases hz : 0 ≤ z.re
  · rw [abs_of_nonneg hz]
    simp [axis, hz]
  rw [abs_of_neg (lt_of_not_ge hz)]
  simp [axis,hz]

theorem axis_abs (hδ : 0 ≤ δ) (i : Bool) (z : ℂ) :
    |(axis δ i z).re| = 4*δ := by
  simp only [axis]
  split <;> simp [abs_of_nonneg hδ]

theorem axis_norm (i : Bool) (δ : ℝ) (z : ℂ) : 1 ≤ ‖axis δ i z‖ := by
  have hi := Complex.abs_im_le_norm (axis δ i z)
  cases i <;> simpa [axis] using hi

theorem axis_short (hδ : 0 ≤ δ) (hd : 16*δ ≤ 1) (i : Bool) (z : ℂ) :
    ‖axis δ i z‖ ≤ 2 := by
  have hi : |(axis δ i z).im| = 1 := by cases i <;> simp [axis]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [axis_abs hδ, hi]
  linarith

theorem axis_root (hδ : 0 < δ) (hd : 16*δ ≤ 1) (hz : side i z ≤ δ*‖z‖) :
    2*δ*‖z‖ ≤ (axis δ i z * z).re := by
  rw [axis_at]
  have hn : ‖z‖ ≤ |z.re| + |side i z| := by
    cases i <;> simpa [side] using Complex.norm_le_abs_re_add_abs_im z
  rcases le_total (side i z) 0 with hu | hu
  · rw [abs_of_nonpos hu] at hn
    linarith only [mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ 4*δ),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-4*δ by linarith) hu,
      mul_nonneg hδ.le (norm_nonneg z)]
  rw [abs_of_nonneg hu] at hn
  have he : 3*‖z‖ ≤ 4*|z.re| := by
    linarith only [hn, hz, mul_le_mul_of_nonneg_right hd (norm_nonneg z), norm_nonneg z]
  linarith only [hz, mul_le_mul_of_nonneg_left he hδ.le]

theorem axis_guard (hδ : 0 < δ) (hw : 16*δ*‖w‖ ≤ side i w) (z : ℂ) :
    (axis δ i z * w).re ≤ -(12*δ*‖w‖) := by
  have hu := (le_abs_self ((axis δ i z).re * w.re)).trans_eq (abs_mul _ _)
  rw [axis_abs hδ.le] at hu
  rw [axis_re]
  linarith only [hu, hw, mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w)
    (show 0 ≤ 4*δ by positivity)]

theorem narrow (h : Valid s r t η) (hd : 16*δ ≤ 1-η-|t|) : 16*δ ≤ 1 := by
  linarith only [h.width, abs_nonneg t, hd]

end UniqueCFT.Geometry.Roll
end
