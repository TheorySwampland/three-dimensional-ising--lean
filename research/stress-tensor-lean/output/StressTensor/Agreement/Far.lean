module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second-nearest leg is moved outward, doubling its exclusion
until its compact window is empty. A linear scale factor is summable
with a constant independent of the number of shells. -/

@[expose] public section
namespace StressTensor.Agreement

theorem far_sum (F : ℕ → ℝ) {n r : ℕ} {a R C : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hR : 0 < R) (hC : 0 ≤ C) (hn : a * n ≤ R)
    (h : ∀ l : ℕ, r ≤ l → l < n → |F l - F (2*l)| ≤ C * (a*l))
    (he : ∀ l : ℕ, n ≤ l → F l = 0) :
    |F r| ≤ 2 * R * C := by
  have bound (k : ℕ) (l : ℕ) (hk : n - l = k) (hl : r ≤ l) (hu : l < n) :
      |F l| ≤ C * (2 * R - a*l) := by
    induction k using Nat.strong_induction_on generalizing l with
    | ind k ih =>
      have hl' : a * l ≤ R :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu.le) ha.le).trans hn
      have hz : |F (2*l)| ≤ C * (2 * R - a * ((2*l : ℕ) : ℝ)) := by
        by_cases hlt : 2*l < n
        · exact ih _ (by omega : n - 2*l < k) _ rfl (by omega) hlt
        rw [he _ (le_of_not_gt hlt), abs_zero]
        apply mul_nonneg hC
        push_cast
        linarith only [hl']
      calc
        _ ≤ |F l - F (2*l)| + |F (2*l)| := by simpa only [sub_zero] using abs_sub_le (F l) (F (2*l)) 0
        _ ≤ C * (a*l) + C * (2 * R - a * ((2*l : ℕ) : ℝ)) := add_le_add (h l hl hu) hz
        _ = _ := by push_cast; ring
  rcases le_or_gt n r with hnr | hnr
  · rw [he _ hnr, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hR.le) hC
  rw [mul_comm _ C]
  exact (bound _ _ rfl le_rfl hnr).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg ha.le (Nat.cast_nonneg _))) hC)

end StressTensor.Agreement
