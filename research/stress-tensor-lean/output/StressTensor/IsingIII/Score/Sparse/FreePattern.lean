module

public import StressTensor.IsingIII.Score.Sparse.FreeToggle
import Mathlib.Tactic.Positivity

/-! Finite energy for every finite pattern in the infinite critical
state, against arbitrary nonnegative continuous exterior weights. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open MeasureTheory QFTModel.Ising3D
open StressTensor.IsingIII.Fluctuation

/-- Indicator of a configuration prescribed on the finite set `S`. -/
def pattern (S : Finset Site) (τ σ : SpinConfiguration) : ℝ :=
  if ∀ x ∈ S, σ x = τ x then 1 else 0

theorem pattern_nonneg (S : Finset Site) (τ σ : SpinConfiguration) : 0 ≤ pattern S τ σ := by
  unfold pattern
  split <;> simp

theorem continuous_pattern (S : Finset Site) (τ : SpinConfiguration) :
    Continuous (pattern S τ) := by
  unfold pattern
  simp only [← Finset.prod_boole]
  refine continuous_finsetProd _ fun x _ => ?_
  exact (continuous_of_discreteTopology (f := fun b : Bool => if b = τ x then (1 : ℝ) else 0)).comp
    (continuous_apply x)

theorem pattern_toggle {S : Finset Site} {x : Site} (hx : x ∉ S) (τ σ : SpinConfiguration) :
    pattern S τ (toggle {x} σ) = pattern S τ σ := by
  have he (y : Site) (hy : y ∈ S) : toggle {x} σ y = σ y := by
    have hne : y ≠ x := fun e => hx (e ▸ hy)
    simp [toggle, hne]
  simp +contextual [pattern, he]

private theorem pattern_split {S : Finset Site} {x : Site} (hx : x ∉ S)
    (τ σ : SpinConfiguration) :
    pattern S τ σ = pattern (insert x S) τ σ + pattern (insert x S) τ (toggle {x} σ) := by
  have hi (ρ : SpinConfiguration) :
      pattern (insert x S) τ ρ = if ρ x = τ x then pattern S τ ρ else 0 := by
    simp only [pattern, Finset.forall_mem_insert, ite_and]
  rw [hi, hi, pattern_toggle hx]
  cases h₁ : σ x <;> cases τ x <;> simp [toggle, h₁]

private theorem pattern_step (ν : CriticalState) {S : Finset Site} {x : Site} (hx : x ∉ S)
    (τ : SpinConfiguration) (F : SpinConfiguration → ℝ) (hc : Continuous F)
    (hn : ∀ σ, 0 ≤ F σ) (hf : ∀ σ, F (toggle {x} σ) = F σ) :
    (∫ σ, F σ * pattern S τ σ ∂ν.val.toMeasure) ≤
      (1 + ratioBound criticalBeta) *
        ∫ σ, F σ * pattern (insert x S) τ σ ∂ν.val.toMeasure := by
  let G (σ : SpinConfiguration) := F σ * pattern (insert x S) τ σ
  have hg : Continuous G := hc.mul (continuous_pattern _ _)
  have he : (fun σ => F σ * pattern S τ σ) = fun σ => G σ + G (toggle {x} σ) := by
    funext σ
    unfold G
    rw [pattern_split hx, mul_add, hf]
  have hi : Integrable G ν.val.toMeasure :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => G (toggle {x} σ)) ν.val.toMeasure :=
    (hg.comp (continuous_toggle _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [he, integral_add hi hj, add_mul, one_mul]
  exact add_le_add le_rfl (integral_toggle_le ν x G hg
    (fun σ => mul_nonneg (hn σ) (pattern_nonneg _ _ _)))

/-- The same strictly positive per-site factor works for every shape,
prescribed pattern, and nonnegative exterior observation. -/
theorem pattern_lower (ν : CriticalState) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ (S : Finset Site) (τ : SpinConfiguration)
      (F : SpinConfiguration → ℝ), Continuous F → (∀ σ, 0 ≤ F σ) →
      (∀ x ∈ S, ∀ σ, F (toggle {x} σ) = F σ) →
      p ^ S.card * (∫ σ, F σ ∂ν.val.toMeasure) ≤
        ∫ σ, F σ * pattern S τ σ ∂ν.val.toMeasure := by
  have hR : 0 < ratioBound criticalBeta := Real.exp_pos _
  have hc : 0 < 1 + ratioBound criticalBeta := by positivity
  refine ⟨(1 + ratioBound criticalBeta)⁻¹, inv_pos.mpr hc,
    inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ hR), ?_⟩
  intro S τ F hF hn hs
  induction S using Finset.induction_on with
  | empty => simp [pattern]
  | @insert x S hx ih =>
    have hS := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    rw [Finset.card_insert_of_notMem hx, pow_succ', mul_assoc, inv_mul_le_iff₀ hc]
    exact hS.trans (pattern_step ν hx τ F hF hn (hs x (Finset.mem_insert_self _ _)))

end StressTensor.IsingIII.Score.Sparse
end
