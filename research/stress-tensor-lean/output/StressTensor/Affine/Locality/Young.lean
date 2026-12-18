module

public import StressTensor.Affine.Norm.Change
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A pointwise comparison of two logarithmic derivatives. Keeping the
relative error as a separate factor permits changing to the common input
law with only fourth moments of the two differentiated densities. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

theorem log_derivative_le {p r s t v w e : ℝ} (hp : 0 < p) (hr : 0 < r) (he : 0 ≤ e)
    (hd : |r - p| ≤ e * p) (hv : p * s = v) (hw : r * t - v = e * (w - v)) :
    |t - s| ≤ 3 * r⁻¹ * e * max |v| |w| := by
  have ha : r * (t - s) = e * (w - v) - (r - p) * s := by rw [← hw, ← hv]; ring
  have hb : |(r - p) * s| ≤ e * |v| := by
    rw [abs_mul, ← hv, abs_mul, abs_of_pos hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  have hc := (abs_sub (e * (w - v)) ((r - p) * s)).trans (add_le_add
    (show |e * (w - v)| ≤ e * (|w| + |v|) by
      rw [abs_mul, abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_left (abs_sub w v) he) hb)
  rw [← ha, abs_mul, abs_of_pos hr] at hc
  apply le_of_mul_le_mul_left _ hr
  rw [show r * (3 * r⁻¹ * e * max |v| |w|) = 3 * e * max |v| |w| by
    rw [mul_assoc, mul_assoc, mul_left_comm r, ← mul_assoc r, mul_inv_cancel₀ hr.ne']
    ring]
  exact hc.trans (by nlinarith only [mul_le_mul_of_nonneg_left (le_max_left |v| |w|) he,
    mul_le_mul_of_nonneg_left (le_max_right |v| |w|) he])

private theorem product_sq (a b : ℝ) : a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

theorem young_four (a b c f : ℝ) :
    a * (b * c * f) ^ 2 ≤ a ^ 8 + b ^ 16 + c ^ 8 + f ^ 4 := by
  have h₁ := product_sq (a * b ^ 2 * c ^ 2) (f ^ 2)
  have h₂ := product_sq ((a * b ^ 2) ^ 2) (c ^ 4)
  have h₃ := product_sq (a ^ 4) (b ^ 8)
  linarith only [h₁, h₂, h₃]

theorem weighted_change_le {q r e v w f a : ℝ}
    (hq : 0 ≤ q) (ha : 0 < a)
    (h : |f| ≤ 3 * r⁻¹ * e * max |v| |w|) :
    q * f ^ 2 ≤ (3 * a) ^ 2 * (q ^ 8 + r⁻¹ ^ 16 + (e / a) ^ 8 + (v ^ 4 + w ^ 4)) := by
  have hm : (max |v| |w|) ^ 4 ≤ v ^ 4 + w ^ 4 := by
    rcases le_total |v| |w| with hv | hw
    · rw [max_eq_right hv, show |w| ^ 4 = w ^ 4 by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]]
      exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left hw, show |v| ^ 4 = v ^ 4 by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]]
    exact le_add_of_nonneg_right (by positivity)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg f) h 2) hq
  rw [sq_abs, show 3 * r⁻¹ * e * max |v| |w| =
      3 * a * (r⁻¹ * (e / a) * max |v| |w|) by
    calc
      _ = 3 * ((a * (e / a)) * r⁻¹ * max |v| |w|) := by rw [mul_div_cancel₀ _ ha.ne']; ring
      _ = _ := by ring, mul_pow, mul_left_comm q] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((young_four q r⁻¹ (e / a) (max |v| |w|)).trans
      (add_le_add le_rfl hm)) (sq_nonneg _))

end StressTensor.Affine.Locality
end
