module

public import UniqueCFT.Entropy.Mutual.Product
public import UniqueCFT.Entropy.Kosaki.Modulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Dimension-independent continuity at product states.

Distance is tested against every real matrix with its operator norm.
The fourth-root estimate is uniform in the matrix dimensions, including
zero error and errors outside the small-parameter range. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder
open scoped Matrix.Norms.L2Operator
open Kosaki

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : Matrix (ι × κ) (ι × κ) ℝ} {τ₁ : Matrix ι ι ℝ} {τ₂ : Matrix κ κ ℝ}
  {C ε t T δ : ℝ}

/-- The unoptimized comparison, with a free mixing parameter and cutoff. -/
theorem info_le_cutoff (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    (h₁ : τ₁.PosSemidef) (ht₁ : τ₁.trace = 1) (h₂ : τ₂.PosSemidef) (ht₂ : τ₂.trace = 1)
    (hC : 0 ≤ C) (hdom : ρ ≤ C • (τ₁ ⊗ₖ τ₂)) (hδ : 0 ≤ δ)
    (hclose : ∀ X, |((ρ - product ρ) * X).trace| ≤ δ * ‖X‖)
    (hε : 0 < ε) (hε' : ε < 1) (hT : 0 < T) :
    info ρ ≤ -Real.log ((1 - ε) ^ 2) +
      δ * (2 * Real.sqrt (C / ε ^ 2 * T) + C / ε ^ 2 * T / 4) + 1 / T := by
  refine (info_le_reference hρ hr h₁ ht₁ h₂ ht₂ hC hdom hε hε'.le).trans ?_
  exact relativeEntropy_le_of_close hρ (product_posSemidef hρ)
    (reference_posSemidef hρ h₁ h₂ hε.le hε'.le) hr (trace_product hr) (by positivity)
    (le_reference hρ h₁ h₂ hC hdom hε hε'.le) (pow_pos (sub_pos.mpr hε') _)
    (pow_le_one₀ (sub_nonneg.mpr hε'.le) (sub_le_self 1 hε.le))
    (product_le_reference hρ h₁ h₂ hε.le hε'.le) hδ hclose hT

theorem info_zero_of_product (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) (h : ρ = product ρ) :
    info ρ = 0 := by
  refine le_antisymm ?_ (info_nonneg hρ hr)
  rw [info_eq_relativeEntropy hρ hr, ← h]
  simpa using (relativeEntropy_le_log hρ hρ hr zero_lt_one (by rw [one_smul]))

private theorem log_le_quarter (hC : 1 ≤ C) (hδ : 1 / 16 ≤ δ) :
    Real.log C ≤ (5 + 2 * Real.sqrt C + C / 4) * δ ^ (1 / 4 : ℝ) := by
  have hc := zero_lt_one.trans_le hC
  have hd : 0 ≤ δ := le_trans (by norm_num) hδ
  have hp : 1 / 2 ≤ δ ^ (1 / 4 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hd _) (by decide : 4 ≠ 0),
      quarter_pow_four hd]
    norm_num
    exact hδ
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hc)
  rw [Real.log_sqrt hc.le] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity :
    0 ≤ 5 + 2 * Real.sqrt C + C / 4))
  nlinarith only [hl, sq_nonneg (Real.sqrt C - 4), Real.sq_sqrt hc.le]

/-- A product domination constant suffices even if neither dominating
factor is the corresponding marginal. -/
theorem info_le_of_close (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    (h₁ : τ₁.PosSemidef) (ht₁ : τ₁.trace = 1) (h₂ : τ₂.PosSemidef) (ht₂ : τ₂.trace = 1)
    (hC : 1 ≤ C) (hdom : ρ ≤ C • (τ₁ ⊗ₖ τ₂)) (hδ : 0 ≤ δ)
    (hclose : ∀ X, |((ρ - product ρ) * X).trace| ≤ δ * ‖X‖) :
    info ρ ≤ (5 + 2 * Real.sqrt C + C / 4) * δ ^ (1 / 4 : ℝ) := by
  rcases hδ.eq_or_lt with hz | hδ
  · have h : ρ = product ρ := by
      apply Matrix.ext_iff_trace_mul_right.mpr
      intro X
      have hh := hclose X
      rw [← hz, zero_mul, abs_nonpos_iff, Matrix.sub_mul, trace_sub, sub_eq_zero] at hh
      exact hh
    rw [info_zero_of_product hρ hr h, ← hz, Real.zero_rpow (by norm_num), mul_zero]
  rcases lt_or_ge δ (1 / 16) with hu | hu
  · obtain ⟨he, he'⟩ := quarter_pos_lt hδ hu
    have hlt := he'.le.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
    have hc := zero_le_one.trans hC
    refine (info_le_reference hρ hr h₁ ht₁ h₂ ht₂ hc hdom he hlt).trans ?_
    exact relativeEntropy_le_quarter hρ (product_posSemidef hρ)
      (reference_posSemidef hρ h₁ h₂ he.le hlt) hr (trace_product hr) hc hδ hu
      (le_reference hρ h₁ h₂ hc hdom he hlt)
      (product_le_reference hρ h₁ h₂ he.le hlt) hclose
  exact (info_le_log hρ hr h₁ ht₁ h₂ ht₂ hC hdom).trans (log_le_quarter hC hu)

end UniqueCFT.Entropy.Mutual
end
