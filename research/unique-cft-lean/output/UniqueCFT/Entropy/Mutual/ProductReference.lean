module

public import UniqueCFT.Entropy.Mutual.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Bounded tests for the upper comparison under a varying matrix size.

The optimizer for the mixed reference gives a test for a scalar multiple
of the true product. Both its norm bound and the integrable majorant
depend only on the domination constant and the mixing parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder
open scoped Matrix.Norms.L2Operator
open Kosaki MeasureTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : Matrix (ι × κ) (ι × κ) ℝ} {τ₁ : Matrix ι ι ℝ} {τ₂ : Matrix κ κ ℝ}
  {C ε t T δ : ℝ}

theorem exists_reference_test (hρ : ρ.PosSemidef) (h₁ : τ₁.PosSemidef) (h₂ : τ₂.PosSemidef)
    (hC : 0 ≤ C) (hdom : ρ ≤ C • (τ₁ ⊗ₖ τ₂)) (hε : 0 < ε) (hε' : ε ≤ 1) (ht : 0 < t) :
    ∃ X : Matrix (ι × κ) (ι × κ) ℝ,
      ‖X‖ ≤ Real.sqrt (C / ε ^ 2) / (2 * Real.sqrt t) ∧
        value ρ (reference ρ τ₁ τ₂ ε) t ≤ objective ρ ((1 - ε) ^ 2 • product ρ) t X := by
  obtain ⟨X, _, hX, hx⟩ := exists_bounded_optimizer hρ
    (reference_posSemidef hρ h₁ h₂ hε.le hε') (div_nonneg hC (sq_nonneg ε))
    (le_reference hρ h₁ h₂ hC hdom hε hε') ht
  exact ⟨X, hx, hX.ge.trans (objective_antitone
    (product_le_reference hρ h₁ h₂ hε.le hε') ρ t X)⟩

theorem integrableOn_reference (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    (h₁ : τ₁.PosSemidef) (h₂ : τ₂.PosSemidef)
    (hC : 0 ≤ C) (hdom : ρ ≤ C • (τ₁ ⊗ₖ τ₂)) (hε : 0 < ε) (hε' : ε ≤ 1) :
    IntegrableOn (fun t => value ρ (reference ρ τ₁ τ₂ ε) t - 1 / (1 + t)) (Set.Ioi 0) := by
  let D := SSA.Resolution.spectral hρ
  let E := SSA.Resolution.spectral (reference_posSemidef hρ h₁ h₂ hε.le hε')
  exact Kosaki.integrableOn D E hr
    (weight_support D E (le_reference hρ h₁ h₂ hC hdom hε hε'))

theorem reference_bound (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    (h₁ : τ₁.PosSemidef) (ht₁ : τ₁.trace = 1) (h₂ : τ₂.PosSemidef) (ht₂ : τ₂.trace = 1)
    (hC : 0 < C) (hdom : ρ ≤ C • (τ₁ ⊗ₖ τ₂)) (hε : 0 < ε) (hε' : ε ≤ 1) (ht : 0 < t) :
    value ρ (reference ρ τ₁ τ₂ ε) t - 1 / (1 + t) ∈
      Set.Icc 0 (min (C / ε ^ 2) (1 / (t * (1 + t)))) := by
  have hχ := reference_posSemidef hρ h₁ h₂ hε.le hε'
  refine ⟨sub_nonneg.mpr (value_ge hρ hχ hr (trace_reference hr ht₁ ht₂) ht), le_min ?_ ?_⟩
  · exact (sub_le_self _ (by positivity)).trans (value_le_of_domination hρ hr
      (div_pos hC (pow_pos hε _)) (le_reference hρ h₁ h₂ hC.le hdom hε hε') ht)
  calc
    _ ≤ 1 / t - 1 / (1 + t) := sub_le_sub (value_le hρ hχ hr ht) le_rfl
    _ = _ := by field_simp; ring

end UniqueCFT.Entropy.Mutual
end
