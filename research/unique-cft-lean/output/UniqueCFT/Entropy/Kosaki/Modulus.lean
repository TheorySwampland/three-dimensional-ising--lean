module

public import UniqueCFT.Entropy.Kosaki.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Optimizing the cutoff and the regularization at the fourth root of the
trace error gives a dimension-free continuity modulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {C δ ε : ℝ}

theorem quarter_pow_four (hδ : 0 ≤ δ) : (δ ^ (1 / 4 : ℝ)) ^ 4 = δ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]
  norm_num

theorem quarter_pos_lt (hδ : 0 < δ) (hδ' : δ < 1 / 16) :
    0 < δ ^ (1 / 4 : ℝ) ∧ δ ^ (1 / 4 : ℝ) < 1 / 2 := by
  refine ⟨Real.rpow_pos_of_pos hδ _, ?_⟩
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h 4
  rw [quarter_pow_four hδ.le] at hh
  linarith

private theorem log_loss (hε : 0 < ε) (hε' : ε < 1 / 2) :
    -Real.log ((1 - ε) ^ 2) ≤ 4 * ε := by
  have hp : 0 < 1 - ε := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hu : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  rw [Real.log_pow]
  norm_num
  linarith

/-- The small-parameter expression after choosing the cutoff to be the
reciprocal of the regularization parameter. -/
theorem cutoff_le_quarter (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    -Real.log ((1 - ε) ^ 2) +
      ε ^ 4 * (2 * Real.sqrt (C / ε ^ 2 * ε⁻¹) + C / ε ^ 2 * ε⁻¹ / 4) + 1 / ε⁻¹ ≤
      (5 + 2 * Real.sqrt C + C / 4) * ε := by
  have hp : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have h₁ : ε ^ 4 * Real.sqrt (C / ε ^ 2 * ε⁻¹) ≤ Real.sqrt C * ε := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hC]
    calc
      _ = C * ε ^ 2 * ε ^ 3 := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hp
  have h₂ : ε ^ 4 * (C / ε ^ 2 * ε⁻¹ / 4) = C / 4 * ε := by field_simp
  rw [one_div, inv_inv]
  linarith only [log_loss hε hε', h₁, h₂]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ χ : Matrix ι ι ℝ}

/-- The reference density can have arbitrary dimension. Its two
comparison factors are those of the regularized marginal product. -/
theorem relativeEntropy_le_quarter
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hχ : χ.PosSemidef)
    (hr : ρ.trace = 1) (hs : σ.trace = 1) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hδ' : δ < 1 / 16)
    (hdom : ρ ≤ (C / (δ ^ (1 / 4 : ℝ)) ^ 2) • χ)
    (hlo : (1 - δ ^ (1 / 4 : ℝ)) ^ 2 • σ ≤ χ)
    (hclose : ∀ X : Matrix ι ι ℝ, |((ρ - σ) * X).trace| ≤ δ * ‖X‖) :
    relativeEntropy ρ χ ≤ (5 + 2 * Real.sqrt C + C / 4) * δ ^ (1 / 4 : ℝ) := by
  obtain ⟨hp, hu⟩ := quarter_pos_lt hδ hδ'
  have ha : 0 < 1 - δ ^ (1 / 4 : ℝ) := by linarith
  have ha' := pow_le_one₀ ha.le (sub_le_self 1 hp.le) (n := 2)
  refine (relativeEntropy_le_of_close hρ hσ hχ hr hs (by positivity) hdom
    (pow_pos ha _) ha' hlo hδ.le hclose (inv_pos.mpr hp)).trans ?_
  have h := cutoff_le_quarter hC hp hu
  rw [quarter_pow_four hδ.le] at h
  exact h

end UniqueCFT.Entropy.Kosaki
end
