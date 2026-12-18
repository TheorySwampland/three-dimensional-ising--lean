module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restore the removed magnetic annuli from outside in. The gain
exponent is chosen strictly below the mass exponent 9/4. A geometric
potential pays the cost of every doubling uniformly in the mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

def cost (e : ℝ) : ℝ := 1 + (2:ℝ)^(9/4-e) / ((2:ℝ)^(9/4-e)-1)

variable {e a B : ℝ}

theorem cost_pos (he : e < 9/4) : 0 < cost e := by
  have hp := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (sub_pos.mpr he)
  have hn := sub_pos.mpr hp
  unfold cost
  positivity

theorem dyadic (X : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (ha : 0 < a) (hu : a*n ≤ 2)
    (he : e < 9/4) (hB : 0 ≤ B)
    (hout : ∀ k : ℕ, n ≤ k → 1 < a*k → |X k| ≤ B)
    (hstep : ∀ k : ℕ, n ≤ k → a*k ≤ 1 → |X k - X (2*k)| ≤ B * (a*k)^(9/4-e)) :
    |X n| ≤ B * cost e := by
  let δ := 9/4-e
  have hd : 0 < δ := sub_pos.mpr he
  let D := (2:ℝ)^δ
  have hd' : 1 < D := Real.one_lt_rpow (by norm_num) hd
  have hp : 0 < D-1 := sub_pos.mpr hd'
  have hr (N k : ℕ) (hk : n ≤ k) (hk' : a*k ≤ 2) (hN : 1 < (2:ℝ)^N * (a*k)) :
      |X k| + B * (a*k)^δ / (D-1) ≤ B * cost e := by
    induction N generalizing k with
    | zero =>
      rw [pow_zero,one_mul] at hN
      change _ ≤ B * (1+D/(D-1))
      rw [mul_add,mul_one,← mul_div_assoc]
      exact add_le_add (hout k hk hN) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk' hd.le) hB) hp.le)
    | succ N ih =>
      by_cases h : 1 < a*k
      · change _ ≤ B * (1+D/(D-1))
        rw [mul_add,mul_one,← mul_div_assoc]
        exact add_le_add (hout k hk h) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk' hd.le) hB) hp.le)
      have hk₁ := le_of_not_gt h
      have hm : a*((2*k:ℕ):ℝ) = 2*(a*k) := by push_cast; ring
      have hi := ih (2*k) (by omega) (by rw [hm]; linarith) (by
        rw [hm,← mul_assoc,← pow_succ]; exact hN)
      rw [hm,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ a*k)] at hi
      have ht : |X k| ≤ B * (a*k)^δ + |X (2*k)| := by
        have h' := abs_add_le (X k - X (2*k)) (X (2*k))
        rw [sub_add_cancel] at h'
        exact h'.trans (add_le_add_left (hstep k hk hk₁) _)
      calc
        _ ≤ B * (a*k)^δ + |X (2*k)| + B * (a*k)^δ/(D-1) := by gcongr
        _ = |X (2*k)| + B * (D * (a*k)^δ)/(D-1) := by field_simp; ring
        _ ≤ B * cost e := hi
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/(a*n)) (by norm_num : (1:ℝ)<2)
  exact (le_add_of_nonneg_right (by positivity)).trans
    (hr N n le_rfl hu ((div_lt_iff₀ (by positivity : 0 < a*n)).mp hN))

end StressTensor.Ward.Remainder
end
