module

public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A periodic pulse of signed intensity `k` has two stationary shoulders of
relative width `τ` per step. Its bend and displacement are written as
the constant-speed trajectory plus bounded periodic corrections. The
displacement is the integral of twice the bend.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology


/-- Average signed intensity over a full step. -/
def mean (τ k : ℝ) : ℝ := (1 - 2 * τ) * k

/-- Integrated unit intensity within one period. -/
def rise (τ x : ℝ) : ℝ := max 0 (x - τ) - max 0 (x - (1 - τ))

/-- Twice the integral of `rise`, in units of one period. -/
def area (τ x : ℝ) : ℝ := max 0 (x - τ) ^ 2 - max 0 (x - (1 - τ)) ^ 2

/-- Signed accumulated bend at position `a`. -/
def bend (h τ k a : ℝ) : ℝ :=
  mean τ k * a + k * h * (rise τ (Int.fract (a / h)) - (1 - 2 * τ) * Int.fract (a / h))

/-- Signed longitudinal displacement at position `a`. -/
def drift (h τ k a : ℝ) : ℝ :=
  mean τ k * a ^ 2 +
    k * h ^ 2 * (area τ (Int.fract (a / h)) - (1 - 2 * τ) * Int.fract (a / h) ^ 2)

theorem mean_neg (τ k : ℝ) : mean τ (-k) = -mean τ k := by simp [mean]

theorem bend_neg (h τ k a : ℝ) : bend h τ (-k) a = -bend h τ k a := by
  rw [bend, bend, mean_neg]
  ring

theorem drift_neg (h τ k a : ℝ) : drift h τ (-k) a = -drift h τ k a := by
  rw [drift, drift, mean_neg]
  ring


variable {h τ a x : ℝ}

theorem rise_start (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) : rise τ 0 = 0 := by
  unfold rise
  rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_zero]

theorem area_start (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) : area τ 0 = 0 := by
  unfold area
  rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self]

theorem rise_end (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) : rise τ 1 = 1 - 2 * τ := by
  unfold rise
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem area_end (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) : area τ 1 = 1 - 2 * τ := by
  unfold area
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private theorem clamp_bounds (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) (hx : 0 ≤ x) :
    max 0 (x - (1 - τ)) ≤ max 0 (x - τ) ∧ max 0 (x - τ) ≤ x :=
  ⟨max_le_max le_rfl (by linarith), max_le hx (sub_le_self _ hτ)⟩

theorem rise_bounds (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) (hx : 0 ≤ x) :
    0 ≤ rise τ x ∧ rise τ x ≤ x := by
  obtain ⟨h₁, h₂⟩ := clamp_bounds hτ hτ' hx
  exact ⟨sub_nonneg.mpr h₁, (sub_le_self _ (le_max_left _ _)).trans h₂⟩

theorem area_bounds (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) (hx : 0 ≤ x) :
    0 ≤ area τ x ∧ area τ x ≤ x ^ 2 := by
  obtain ⟨h₁, h₂⟩ := clamp_bounds hτ hτ' hx
  exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left _ _) h₁ 2),
    (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (le_max_left _ _) h₂ 2)⟩

private theorem correction (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) {y : ℝ}
    (hy : 0 ≤ y ∧ y ≤ x) (hx : x ≤ 1) : |y - (1 - 2 * τ) * x| ≤ 1 := by
  have hx₀ := hy.1.trans hy.2
  have h₁ := mul_nonneg (by linarith : 0 ≤ 1 - 2 * τ) hx₀
  have h₂ := mul_le_of_le_one_left hx₀ (by linarith : 1 - 2 * τ ≤ 1)
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, hx, hy.1, hy.2]

theorem bend_error (k a : ℝ) (hh : 0 < h) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) :
    |bend h τ k a - mean τ k * a| ≤ |k| * h := by
  rw [bend, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hh]
  exact mul_le_of_le_one_right (by positivity)
    (correction hτ hτ' (rise_bounds hτ hτ' (Int.fract_nonneg _)) (Int.fract_lt_one _).le)

theorem drift_error (k a : ℝ) (_hh : 0 < h) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 2) :
    |drift h τ k a - mean τ k * a ^ 2| ≤ |k| * h ^ 2 := by
  rw [drift, add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h)]
  refine mul_le_of_le_one_right (by positivity)
    (correction hτ hτ' (area_bounds hτ hτ' (Int.fract_nonneg _)) ?_)
  exact pow_le_one₀ (Int.fract_nonneg _) (Int.fract_lt_one _).le

theorem bend_bound (k : ℝ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) (_ha : 0 ≤ a) :
    |bend h τ k a - mean τ k * a| ≤ 2 * |k| * h := by
  refine (bend_error k a hh hτ.le (by linarith)).trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) one_le_two

theorem drift_bound (k : ℝ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) (_ha : 0 ≤ a) :
    |drift h τ k a - mean τ k * a ^ 2| ≤ 2 * |k| * h ^ 2 := by
  refine (drift_error k a hh hτ.le (by linarith)).trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) one_le_two

theorem bend_end (k : ℝ) (m : ℕ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    bend h τ k (m * h) = mean τ k * (m * h) := by
  rw [bend, mul_div_cancel_right₀ _ hh.ne', Int.fract_natCast, rise_start hτ.le (by linarith)]
  ring

theorem drift_end (k : ℝ) (m : ℕ) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) :
    drift h τ k (m * h) = mean τ k * (m * h) ^ 2 := by
  rw [drift, mul_div_cancel_right₀ _ hh.ne', Int.fract_natCast, area_start hτ.le (by linarith)]
  ring

end UniqueCFT.Geometry.Pulse
end
