module

public import Mathlib.NumberTheory.Harmonic.Bounds

/-! Finite reciprocal sums used in the insertion estimates. -/

public section

open scoped BigOperators

namespace NonzeroQFT

/-- The cubic reciprocal sum is bounded uniformly in the cutoff. -/
theorem insertion_cubic_sum_le (M : ℕ) :
    (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ)⁻¹) ^ 3) ≤ 2 := by
  obtain _ | M := M
  · simp
  have hbound (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ)⁻¹) ^ 3) ≤
        2 - (((n + 1 : ℕ) : ℝ)⁻¹) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : (((n + 1 + 1 : ℕ) : ℝ)⁻¹) ^ 3 ≤
          (((n + 1 : ℕ) : ℝ)⁻¹) - (((n + 1 + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast
        have h₁ : 0 < (n : ℝ) + 1 := by positivity
        have h₂ : 0 < (n : ℝ) + 1 + 1 := by positivity
        field_simp [h₁, h₂]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
  exact (hbound M).trans (sub_le_self _ (by positivity))

/-- The first reciprocal sum grows at most logarithmically in the cutoff. -/
theorem insertion_harmonic_sum_le (M : ℕ) :
    (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ)⁻¹) ≤ 2 * Real.log (Real.exp 1 + M) := by
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hlog : 1 ≤ Real.log (Real.exp 1 + M) := calc
    1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hM)
  have hlogM : Real.log M ≤ Real.log (Real.exp 1 + M) := by
    by_cases hzero : M = 0
    · simp [hzero]
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero))
        (le_add_of_nonneg_left (Real.exp_nonneg 1))
  have hsum := harmonic_le_one_add_log M
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hsum
  linarith

end NonzeroQFT
