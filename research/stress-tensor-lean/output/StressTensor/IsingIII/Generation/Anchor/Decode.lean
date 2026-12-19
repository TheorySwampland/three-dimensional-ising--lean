module

public import UniqueCFT.Conformal.Domain.PlaneTruncate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three pair products determine two separate truncations multiplied
by a bounded even weight on the third window. No division occurs on
the operator domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Anchor

open UniqueCFT.Diamond.Domain.Magnetic.Plane (truncate truncate_bound)

/-- The first recovered real number is nonnegative. All three products
are unchanged by simultaneous sign reversal of the original readings. -/
def decode (n m l : ℕ) (w : ℝ × ℝ × ℝ) : ℝ :=
  let x := Real.sqrt (w.1 * w.2.1 / w.2.2)
  let z := Real.sqrt (w.2.1 * w.2.2 / w.1)
  truncate n x * truncate m (w.1 / x) * (truncate l z) ^ 2

theorem measurable_decode (n m l : ℕ) : Measurable (decode n m l) := by
  unfold decode truncate
  fun_prop

theorem decode_bound (n m l : ℕ) (w : ℝ × ℝ × ℝ) :
    |decode n m l w| ≤ (n : ℝ) * m * l ^ 2 := by
  simp only [decode, abs_mul, abs_pow]
  exact mul_le_mul
    (mul_le_mul (truncate_bound _ _) (truncate_bound _ _) (abs_nonneg _) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) (truncate_bound _ _) _) (by positivity) (by positivity)

private theorem cut_zero (n : ℕ) : truncate n 0 = 0 := by
  simp [truncate]

private theorem cut_neg (n : ℕ) (x : ℝ) : truncate n (-x) = -truncate n x := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold truncate
  rcases le_total x (-(n : ℝ)) with hx | hx
  · rw [min_eq_left (by linarith : (n : ℝ) ≤ -x), max_eq_right (by linarith : -(n : ℝ) ≤ n),
      max_eq_left ((min_le_right _ x).trans hx), neg_neg]
  rcases le_total x (n : ℝ) with hy | hy
  · rw [min_eq_right (by linarith : -x ≤ (n : ℝ)), max_eq_right (by linarith : -(n : ℝ) ≤ -x),
      min_eq_right hy, max_eq_right hx]
  rw [max_eq_left ((min_le_right _ (-x)).trans (by linarith : -x ≤ -(n : ℝ))),
    min_eq_left hy, max_eq_right (by linarith : -(n : ℝ) ≤ n)]

/-- This identity also holds on all three coordinate hyperplanes. -/
theorem decode_products (n m l : ℕ) (x y z : ℝ) :
    decode n m l (x*y, x*z, y*z) =
      truncate n x * truncate m y * (truncate l z * truncate l z) := by
  by_cases hx : x = 0
  · simp [decode, hx, cut_zero]
  by_cases hy : y = 0
  · simp [decode, hy, cut_zero]
  by_cases hz : z = 0
  · simp [decode, hz, cut_zero]
  have hx' : x*y * (x*z) / (y*z) = x ^ 2 := by field_simp
  have hz' : x*z * (y*z) / (x*y) = z ^ 2 := by field_simp
  have he : truncate l |z| ^ 2 = truncate l z * truncate l z := by
    rcases lt_or_gt_of_ne hz with h | h
    · rw [abs_of_neg h, cut_neg, neg_sq, sq]
    rw [abs_of_pos h, sq]
  simp only [decode, hx', hz', Real.sqrt_sq_eq_abs, he]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [abs_of_neg h, show x*y / -x = -y by field_simp, cut_neg, cut_neg, neg_mul_neg]
  rw [abs_of_pos h, mul_div_cancel_left₀ _ hx]

end StressTensor.IsingIII.Generation.Anchor
end
