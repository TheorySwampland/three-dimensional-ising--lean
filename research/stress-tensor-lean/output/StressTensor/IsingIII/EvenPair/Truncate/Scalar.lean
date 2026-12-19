module

public import UniqueCFT.Conformal.Magnetic.TraceRapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A scalar truncation estimate for two readings. The larger absolute
reading controls the product error. A weighted square then separates
the one-variable quadratic truncation error from the sixth moment. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Truncate

open UniqueCFT.Modular

theorem truncate_error {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |truncate M x| ≤ |x| ∧ |truncate M x - x| = max 0 (|x| - M) := by
  unfold truncate
  rcases le_total x (-M) with h | h
  · rw [min_eq_left (by linarith), max_eq_left h, abs_neg, abs_of_nonneg hM,
      abs_of_nonpos (by linarith : x ≤ 0), abs_of_nonneg (by linarith : 0 ≤ -M - x),
      max_eq_right (by linarith : 0 ≤ -x - M)]
    constructor <;> linarith
  rcases le_total M x with k | k
  · rw [min_eq_right k, max_eq_right (neg_le_self hM), abs_of_nonneg hM,
      abs_of_nonneg (hM.trans k), abs_of_nonpos (by linarith : M - x ≤ 0),
      max_eq_right (sub_nonneg.mpr k)]
    constructor <;> linarith
  rw [min_eq_left k, max_eq_right h, sub_self, abs_zero,
    max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨h,k⟩))]
  exact ⟨le_rfl, rfl⟩

def cost (r M x : ℝ) : ℝ :=
  2 * ((r⁻¹)^2 * |truncate M x - x|^2 + r^2 * x^6)

theorem cost_nonneg (r M x : ℝ) : 0 ≤ cost r M x := by
  unfold cost
  positivity

theorem dominant {M r x y : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hxy : |y| ≤ |x|) :
    |truncate M x * truncate M y - x * y|^2 ≤ cost r M x := by
  have h₁ := truncate_error hM x
  have h₂ := truncate_error hM y
  have he : |truncate M y - y| ≤ |truncate M x - x| := by
    rw [h₁.2, h₂.2]
    exact max_le_max le_rfl (by linarith)
  have hx : |truncate M x - x| ≤ |x| := by
    rw [h₁.2]
    exact max_le (abs_nonneg _) (sub_le_self _ hM)
  have hp : |truncate M x * truncate M y - x * y| ≤ 2 * |truncate M x - x| * |x| := by
    rw [show truncate M x * truncate M y - x * y =
      (truncate M x - x) * truncate M y + x * (truncate M y - y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, two_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h₂.1.trans hxy) (abs_nonneg _))
      ((mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (mul_comm _ _))
  refine (pow_le_pow_left₀ (abs_nonneg _) hp 2).trans ?_
  have hy : 2 * |truncate M x - x| * |x|^3 ≤
      (r⁻¹)^2 * |truncate M x - x|^2 + r^2 * x^6 := by
    have h := sq_nonneg (r⁻¹ * |truncate M x - x| - r * |x|^3)
    rw [sub_sq, mul_pow, mul_pow r, ← pow_mul, show 3 * 2 = 6 by decide,
      Even.pow_abs (by decide : Even 6)] at h
    have he' : 2 * (r⁻¹ * |truncate M x - x|) * (r * |x|^3) =
        2 * |truncate M x - x| * |x|^3 := by field_simp
    linarith only [h, he']
  unfold cost
  nlinarith only [hy, mul_le_mul_of_nonneg_right hx
    (show 0 ≤ |truncate M x - x| * |x|^2 by positivity)]

theorem product_error {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (x y : ℝ) :
    |truncate M x * truncate M y - x * y|^2 ≤ cost r M x + cost r M y := by
  rcases le_total |y| |x| with h | h
  · exact (dominant hM hr h).trans (le_add_of_nonneg_right (cost_nonneg _ _ _))
  rw [mul_comm (truncate M x), mul_comm x]
  exact (dominant hM hr h).trans (le_add_of_nonneg_left (cost_nonneg _ _ _))

#check @truncate_error
#print axioms truncate_error
#check @cost
#print axioms cost
#check @cost_nonneg
#print axioms cost_nonneg
#check @dominant
#print axioms dominant
#check @product_error
#print axioms product_error

end StressTensor.IsingIII.EvenPair.Truncate
end
