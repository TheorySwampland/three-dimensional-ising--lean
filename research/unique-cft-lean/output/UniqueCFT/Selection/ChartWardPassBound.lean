module

public import UniqueCFT.Selection.ChartWardPass
public import UniqueCFT.Selection.ChartWardCompression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Stability of the transfer from a redundant label space. The kernel
term is absorbed using only the gap inverse on the kernel and the size
of the step perturbation on the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.ChartWard

open scoped Matrix Matrix.Norms.Frobenius

variable {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]

/-- Absorb a near-intertwining error with a uniformly invertible
kernel gap. The conclusion is independent of a prior bound on Y. -/
theorem kernel_bound [DecidableEq ι] [DecidableEq γ] (B : Matrix ι ι ℝ)
    (Y : Matrix ι γ ℝ) {C V : Matrix γ γ ℝ} (hC : (1 - C) * V = 1)
    (hsmall : ‖1 - B‖ * ‖V‖ ≤ 1 / 2) :
    ‖Y‖ ≤ 2 * ‖B * Y - Y * C‖ * ‖V‖ := by
  have heq : Y = ((B * Y - Y * C) + (1 - B) * Y) * V := by
    rw [show B * Y - Y * C + (1 - B) * Y = Y * (1 - C) by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
      abel]
    rw [Matrix.mul_assoc, hC, Matrix.mul_one]
  have hle := (norm_add_le (B * Y - Y * C) ((1 - B) * Y)).trans
    (add_le_add_right (Matrix.frobenius_norm_mul _ _) _)
  have hle' := (Matrix.frobenius_norm_mul _ V).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  rw [← heq] at hle'
  linarith only [hle', mul_le_mul_of_nonneg_right hsmall (norm_nonneg Y)]

/-- The projected label-step error includes the part that remains
after subtracting the kernel contribution. -/
theorem label_bound [DecidableEq ι] [DecidableEq γ] (B : Matrix ι ι ℝ)
    (W : Matrix ι κ ℝ) (F : Matrix κ κ ℝ) (Y : Matrix ι γ ℝ) (E : Matrix γ κ ℝ)
    {C V : Matrix γ γ ℝ} (hC : (1 - C) * V = 1) (hsmall : ‖1 - B‖ * ‖V‖ ≤ 1 / 2) :
    ‖B * W - W * F‖ ≤ ‖B * W - W * F - Y * E‖ + 2 * ‖B * Y - Y * C‖ * ‖V‖ * ‖E‖ := by
  have hle := norm_add_le (B * W - W * F - Y * E) (Y * E)
  rw [sub_add_cancel] at hle
  exact hle.trans (add_le_add_right ((Matrix.frobenius_norm_mul Y E).trans
    (mul_le_mul_of_nonneg_right (kernel_bound B Y hC hsmall) (norm_nonneg _))) _)

/-- Error in a two-sided product, including rectangular factors. -/
theorem triple_bound (X : Matrix ι κ ℝ) (A : Matrix κ κ ℝ) (Y : Matrix κ ι ℝ) :
    ‖X * A * Y‖ ≤ ‖X‖ * ‖A‖ * ‖Y‖ :=
  (Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))

/-- Push the inverse pairing through a rectangular readout, retaining
both the error in the readout and the label reciprocity error. -/
theorem push_bound [DecidableEq κ] (B : Matrix ι ι ℝ) (W : Matrix ι κ ℝ)
    (F : Matrix κ κ ℝ) {H U : Matrix κ κ ℝ} (hu : H * U = 1) (hu' : U * H = 1) :
    ‖B * push W U - push W U * Bᵀ‖ ≤
      ‖W‖ * (‖U‖ * ‖H * F - Fᵀ * H‖ * ‖U‖) * ‖W‖ +
        2 * ‖B * W - W * F‖ * ‖U‖ * ‖W‖ := by
  rw [push_defect B W F U, inverse_defect hu hu' F]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · have h := triple_bound W (U * (H * F - Fᵀ * H) * U) Wᵀ
    rw [Matrix.frobenius_norm_transpose] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (triple_bound _ _ _) (norm_nonneg _)) (norm_nonneg _))
  · let Z := B * W - W * F
    have h₁ := triple_bound Z U Wᵀ
    have h₂ := triple_bound W U Zᵀ
    rw [Matrix.frobenius_norm_transpose] at h₁ h₂
    apply (norm_sub_le _ _).trans
    exact (add_le_add h₁ h₂).trans_eq (by dsimp only [Z]; ring)

/-- The pairing on the reduced coordinates inherits the estimate after
inverting the pushed form. -/
theorem dual_bound [DecidableEq ι] {R₀ K : Matrix ι ι ℝ}
    (hk : K * R₀ = 1) (hk' : R₀ * K = 1) (B : Matrix ι ι ℝ) :
    ‖K * B - Bᵀ * K‖ ≤ ‖K‖ * ‖B * R₀ - R₀ * Bᵀ‖ * ‖K‖ := by
  rw [dual_defect hk hk' B]
  exact triple_bound _ _ _

/-- Difference of inverse forms at consecutive scales. -/
theorem inverse_change [DecidableEq ι] {H U H' U' : Matrix ι ι ℝ}
    (hu : H * U = 1) (hu' : U' * H' = 1) :
    ‖U' - U‖ ≤ ‖U'‖ * ‖H' - H‖ * ‖U‖ := by
  have heq : U' - U = U' * (H - H') * U := by
    rw [mul_sub, sub_mul, hu', one_mul, mul_assoc, hu, mul_one]
  rw [heq, norm_sub_rev H']
  exact triple_bound _ _ _

/-- Variation of the pushed form without the symbols for transposed norms. -/
theorem push_change (W W' : Matrix ι κ ℝ) (U U' : Matrix κ κ ℝ) :
    ‖push W' U' - push W U‖ ≤ ‖W' - W‖ * ‖U'‖ * ‖W'‖ +
      ‖W‖ * ‖U' - U‖ * ‖W'‖ + ‖W‖ * ‖U‖ * ‖W' - W‖ := by
  simpa only [push, pairing, Matrix.transpose_transpose, ← Matrix.transpose_sub,
    Matrix.frobenius_norm_transpose] using pairing_change Wᵀ W'ᵀ U U' Wᵀ W'ᵀ

end UniqueCFT.Selection.ChartWard
end
