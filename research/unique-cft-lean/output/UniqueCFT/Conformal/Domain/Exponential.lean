module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At frequency 16^n use relative heat time 2^(-n) / 5. The fifth
difference has order 32^(-n), and the thermal estimate with cubic
time exponent is stronger than the same bound at all five samples. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

def heatWidth (n : ℕ) : ℝ := 1 / 5 * (1 / 2 : ℝ)^n

def heatCost (c : ℝ) : ℝ := (Nat.factorial 5 : ℝ) / (c / 125)^5

theorem heatWidth_pos (n : ℕ) : 0 < heatWidth n := by unfold heatWidth; positivity

theorem heatWidth_fifth (n : ℕ) : (heatWidth n)^5 ≤ (1 / 32 : ℝ)^n := by
  unfold heatWidth
  rw [mul_pow, pow_right_comm, show ((1 / 2 : ℝ)^5) = 1 / 32 by norm_num]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

theorem heat_sample_le {k : ℕ} (hk : k ≤ 5) (n : ℕ) : k * heatWidth n ≤ 1 := by
  have h₁ : (k : ℝ) ≤ 5 := by exact_mod_cast hk
  have h₂ := pow_le_one₀ (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num) (n := n)
  exact (mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 1/5))
    (heatWidth_pos n).le (by norm_num)).trans_eq (by norm_num)

theorem heat_exp_le {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    Real.exp (-(c * (k * heatWidth n)^3 * 16^n)) ≤ heatCost c * (1 / 32 : ℝ)^n := by
  have hs : heatWidth n ≤ k * heatWidth n :=
    le_mul_of_one_le_left (heatWidth_pos n).le (by exact_mod_cast hk)
  have he : c * heatWidth n ^ 3 * 16^n = c / 125 * 2^n := by
    rw [heatWidth, mul_pow, pow_right_comm, mul_assoc c, mul_assoc]
    rw [← mul_pow, show (1 / 2 : ℝ)^3 * 16 = 2 by norm_num]
    ring
  calc
    _ ≤ Real.exp (-(c / 125 * 2^n)) := by
      rw [← he, Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (heatWidth_pos n).le hs 3) hc.le) (by positivity)
    _ ≤ ((c / 125 * 2^n)^5 / (Nat.factorial 5 : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (Real.pow_div_factorial_le_exp _ (by positivity) 5)
    _ = _ := by
      rw [heatCost, mul_pow, pow_right_comm, show (2 : ℝ)^5 = 32 by norm_num,
        one_div, inv_pow, inv_div]
      ring

end UniqueCFT.Diamond.Domain
end
