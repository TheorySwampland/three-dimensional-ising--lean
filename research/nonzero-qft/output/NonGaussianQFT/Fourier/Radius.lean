module

public import NonGaussianQFT.Fourier.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Choosing an integer radius from the coordinate dispersions of a frequency. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

theorem dispersion_le_four (t : ℝ) : dispersion t ≤ 4 := by
  unfold dispersion
  linarith [Real.neg_one_le_cos t]

private theorem exists_diagonal_frequency {k : ℕ} (hk : 0 < k) :
    ∃ t : ℝ, (k : ℝ)^2 * dispersion t = 4 := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : 1 ≤ (k : ℝ)^2 := one_le_pow₀ hk1
  have h₁ : -1 ≤ 1 - 2 / (k : ℝ)^2 := by
    have h := div_le_self (by norm_num : (0 : ℝ) ≤ 2) hsq
    linarith
  have h₂ : 1 - 2 / (k : ℝ)^2 ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨Real.arccos (1 - 2 / (k : ℝ)^2), ?_⟩
  rw [dispersion, Real.cos_arccos h₁ h₂, sub_sub_cancel]
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  field_simp
  norm_num

/-- The largest admissible radius either reaches the prescribed scale or
has a coordinate whose dispersion is at least the inverse radius squared. -/
theorem exists_dispersion_radius (θ : Fin 3 → ℝ) (r : ℕ) (hr : 0 < r) :
    ∃ k : ℕ, 0 < k ∧ k ≤ r ∧ ∃ t : ℝ, (k : ℝ)^2 * dispersion t = 4 ∧
      (∀ i, dispersion (θ i) ≤ dispersion t) ∧
      (r : ℝ)^2 ≤ (k : ℝ)^2 * (1 + (r : ℝ)^2 * ∑ i, dispersion (θ i)) := by
  classical
  let P (k : ℕ) := ∀ i, (k : ℝ)^2 * dispersion (θ i) ≤ 4
  have h₁ : P 1 := fun i => by simpa using dispersion_le_four (θ i)
  let k := Nat.findGreatest P r
  have hk : 0 < k := Nat.le_findGreatest hr h₁
  have hkr : k ≤ r := Nat.findGreatest_le r
  have hs : P k := Nat.findGreatest_spec hr h₁
  obtain ⟨t, ht⟩ := exists_diagonal_frequency hk
  refine ⟨k, hk, hkr, t, ht, fun i => ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (Nat.cast_pos.mpr hk : 0 < (k : ℝ)))).mp
    exact (hs i).trans_eq ht.symm
  let D := ∑ i, dispersion (θ i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => dispersion_nonneg _
  rcases hkr.eq_or_lt with he | he
  · rw [he]
    exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hD))
  have hn : ¬ P (k + 1) := Nat.findGreatest_is_greatest k.lt_succ_self he
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hiD : dispersion (θ i) ≤ D := Finset.single_le_sum
    (fun _ _ => dispersion_nonneg _) (Finset.mem_univ i)
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hnext : ((k + 1 : ℕ) : ℝ)^2 ≤ 4 * (k : ℝ)^2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, ← mul_pow, Nat.cast_add, Nat.cast_one]
    gcongr
    linarith
  have hbound : 1 ≤ (k : ℝ)^2 * D := by
    have h := (lt_of_not_ge hi).trans_le (mul_le_mul hnext hiD (dispersion_nonneg _) (by positivity))
    linarith
  calc
    _ ≤ (r : ℝ)^2 * ((k : ℝ)^2 * D) := le_mul_of_one_le_right (sq_nonneg _) hbound
    _ ≤ (k : ℝ)^2 * (1 + (r : ℝ)^2 * D) := by nlinarith [sq_nonneg (k : ℝ)]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
