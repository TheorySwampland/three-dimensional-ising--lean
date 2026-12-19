module

public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-! Equal subdivisions of a chord in the closed ball. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

/-- All grid points stay in the closed ball, and the first half lies
strictly within δ of the initial point. -/
theorem exists_grid {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} {r δ : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hd : dist y x < 2 * δ)
    (n : ℕ) (hn : 0 < n) :
    ∃ h : X, x + (2 * n) • h = y ∧
      (∀ k : ℕ, k ≤ 2 * n → ‖x + k • h‖ ≤ r) ∧
      ∀ k : ℕ, k ≤ n → dist (x + k • h) x < δ := by
  let m : ℝ := ((2 * n : ℕ) : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hn)
  let h : X := m⁻¹ • (y - x)
  have step (k : ℕ) : k • h = ((k : ℝ) / m) • (y - x) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, div_eq_mul_inv, mul_smul]
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [step, div_self hm.ne', one_smul, add_sub_cancel]
  · intro k hk
    rw [step, ← mem_closedBall_zero_iff]
    exact (convex_closedBall (0 : X) r).add_smul_sub_mem
      (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
      ⟨div_nonneg (Nat.cast_nonneg k) hm.le, (div_le_one hm).mpr (Nat.cast_le.mpr hk)⟩
  intro k hk
  have hf : (k : ℝ) / m ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm zero_lt_two, one_mul, mul_comm]
    unfold m
    exact_mod_cast Nat.mul_le_mul_left 2 hk
  rw [step, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg k) hm.le)]
  rw [dist_eq_norm] at hd
  exact (mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans_lt (by linarith only [hd])

end StressTensor.IsingIII.OPE.Buffered.Magnetic
