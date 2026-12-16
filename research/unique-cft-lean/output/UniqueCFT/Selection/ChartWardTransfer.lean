module

public import UniqueCFT.Selection.ChartWard
public import UniqueCFT.Selection.ChartWardExponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! From the summed residual to a finite step. All estimates use the
Frobenius norm. The step may itself differ from the matrix exponential
by a small error, and the pairing may change from step to step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.ChartWard

open NormedSpace
open scoped Matrix Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integral formula at any real time, without a symmetry hypothesis
on the pairing. -/
theorem transfer_identity (H D : Matrix ι ι ℝ) (τ : ℝ) :
    H * exp (τ • D) - (exp (τ • D))ᵀ * H =
      ∫ s in (0 : ℝ)..τ, exp (s • Dᵀ) * (H * D - Dᵀ * H) * exp ((τ - s) • D) := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  exact exp_defect D Dᵀ H τ

/-- Exact reciprocity is preserved under exponentiation. -/
theorem exp_symmetry {H D : Matrix ι ι ℝ} (h : H * D = Dᵀ * H) (τ : ℝ) :
    H * exp (τ • D) = (exp (τ • D))ᵀ * H := by
  apply sub_eq_zero.mp
  rw [transfer_identity, h, sub_self]
  simp

/-- Perturbing the step by a small amount changes its defect by at
most twice the product of the pairing norm and the perturbation. -/
theorem perturb_step (H B A : Matrix ι ι ℝ) :
    ‖H * B - Bᵀ * H‖ ≤ ‖H * A - Aᵀ * H‖ + 2 * ‖H‖ * ‖B - A‖ := by
  have heq : H * B - Bᵀ * H =
      (H * A - Aᵀ * H) + (H * (B - A) - (B - A)ᵀ * H) := by
    rw [Matrix.transpose_sub, mul_sub, sub_mul]
    abel
  have h₂ := norm_mul_le (B - A)ᵀ H
  rw [Matrix.frobenius_norm_transpose] at h₂
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans
    (by linarith only [norm_mul_le H (B - A), h₂])) _)

/-- A common comparison constant for bounded label generators and pairings.
The only approximation term is the discrepancy in the actual step. -/
theorem uniform_step_bound (ι : Type*) [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (hτ : 0 ≤ τ) (K : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ D H H' B : Matrix ι ι ℝ, ‖D‖ ≤ K → ‖H‖ ≤ K →
      ‖H * B - Bᵀ * H‖ + ‖H' - H‖ ≤
        C * (‖Dᵀ * H - H * D‖ + ‖H' - H‖ + ‖B - exp (τ • D)‖) := by
  obtain ⟨c, hc, hbound⟩ := uniform_exp_defect (Matrix ι ι ℝ) hτ K
  let C := max c (max 1 (2 * K))
  have h₁ : c ≤ C := le_max_left _ _
  have h₂ : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 2 * K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hc.trans h₁, ?_⟩
  intro D H H' B hD hH
  have hd := hbound D Dᵀ H hD ((Matrix.frobenius_norm_transpose D).trans_le hD)
  rw [← Matrix.transpose_smul, norm_sub_rev (H * D)] at hd
  erw [Matrix.exp_transpose (τ • D)] at hd
  have hle : 2 * ‖H‖ ≤ C := (by gcongr : 2 * ‖H‖ ≤ 2 * K).trans h₃
  have hpert := perturb_step H B (exp (τ • D))
  have hcmp := hd.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have hstep := mul_le_mul_of_nonneg_right hle (norm_nonneg (B - exp (τ • D)))
  have hdiff := le_mul_of_one_le_left (norm_nonneg (H' - H)) h₂
  rw [mul_add, mul_add, add_right_comm (C * _)]
  exact add_le_add (hpert.trans (add_le_add hcmp hstep)) hdiff

/-- The test on two marked windows controls step reciprocity with a
single constant. There is no requirement that each of the ten terms
be small by itself. -/
theorem uniform_test_bound (ι : Type*) [Fintype ι] [DecidableEq ι]
    {τ : ℝ} (hτ : 0 ≤ τ) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (K K' : (Pair → ℝ) →+ Matrix ι ι ℝ) (D B : Matrix ι ι ℝ)
      (χ ψ : Point → ℝ), Differentiable ℝ χ → Differentiable ℝ ψ →
      ‖D‖ ≤ R → ‖K (weight (window χ ψ))‖ ≤ R →
      ‖K (weight (window χ ψ)) * B - Bᵀ * K (weight (window χ ψ))‖ +
        ‖(K' - K) (weight (window χ ψ))‖ ≤
      C * (‖∑ v ∈ ten, residual K D v (coefficient v * window χ ψ)‖ +
        ‖(K' - K) (weight (window χ ψ))‖ + ‖B - exp (τ • D)‖) := by
  obtain ⟨C, hc, h⟩ := uniform_step_bound ι hτ R
  refine ⟨C, hc, ?_⟩
  intro K K' D B χ ψ hχ hψ hD hK
  rw [sum_residual K D (differentiable_window hχ hψ)]
  exact h D _ (K' (weight (window χ ψ))) B hD hK

end UniqueCFT.Selection.ChartWard
end
