module

public import UniqueCFT.Conformal.Domain.HigherTail
public import UniqueCFT.Conformal.Domain.Thermal

/-! Heat sampling at arbitrary derivative order. For order j the step
is 2⁻ⁿ/(j+1). Even the last sample stays in the admissible interval,
and the first gains an exponential in 2ⁿ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Resolution

def step (j n : ℕ) : ℝ := ((j:ℝ)+1)⁻¹ * (1/2:ℝ)^n

def sampleCost (c : ℝ) (j : ℕ) : ℝ :=
  (Nat.factorial j : ℝ) / (c * ((j:ℝ)+1)⁻¹ ^ 3)^j

theorem step_pos (j n : ℕ) : 0 < step j n := by unfold step; positivity

theorem step_power (m n : ℕ) :
    step (order m) n ^ order m ≤ rate m ^ n := by
  rw [step,mul_pow,pow_right_comm,rate]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by simp)))

theorem sample_le {k j : ℕ} (hk : k ≤ j) (n : ℕ) : (k:ℝ) * step j n ≤ 1 := by
  rw [step,← mul_assoc]
  have ha : (k:ℝ) * ((j:ℝ)+1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact (show (k:ℝ) ≤ j by exact_mod_cast hk).trans (le_add_of_nonneg_right zero_le_one)
  exact (mul_le_of_le_one_left (by positivity) ha).trans
    (pow_le_one₀ (by norm_num) (by norm_num))

theorem sample_exp {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 0 < k) (m n : ℕ) :
    Real.exp (-(c * (k * step (order m) n)^3 * 16^n)) ≤
      sampleCost c (order m) * rate m ^ n := by
  let j := order m
  have hs : step j n ≤ k * step j n :=
    le_mul_of_one_le_left (step_pos _ _).le (by exact_mod_cast hk)
  have he : c * step j n ^ 3 * 16^n = c * ((j:ℝ)+1)⁻¹ ^ 3 * 2^n := by
    rw [step,mul_pow,pow_right_comm,mul_assoc c,mul_assoc]
    rw [← mul_pow,show (1/2:ℝ)^3 * 16 = 2 by norm_num,mul_assoc]
  let b := c * ((j:ℝ)+1)⁻¹ ^ 3
  have hb : 0 < b := by unfold b; positivity
  calc
    _ ≤ Real.exp (-(b * 2^n)) := by
      rw [show b * 2^n = _ from he.symm,Real.exp_le_exp,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (step_pos _ _).le hs 3) hc.le) (by positivity)
    _ ≤ ((b * 2^n)^j / (Nat.factorial j : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (Real.pow_div_factorial_le_exp _ (by positivity) j)
    _ = _ := by
      change _ = (Nat.factorial j : ℝ) / b^j * ((1/2:ℝ)^j)^n
      rw [mul_pow,pow_right_comm,one_div,inv_pow,inv_pow,inv_div]
      ring

end UniqueCFT.Diamond.Domain.Resolution
end
