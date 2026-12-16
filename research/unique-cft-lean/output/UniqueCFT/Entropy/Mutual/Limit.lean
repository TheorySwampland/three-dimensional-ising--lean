module

public import UniqueCFT.Entropy.Mutual.Continuity
import Mathlib.Tactic.Positivity

/-! The dominating factors can vary with the finite volume.
Only the domination constant enters the information estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder
open Filter
open scoped Matrix.Norms.L2Operator Topology

section
variable {ι κ : Type*}

/-- Existence of two normalized reference factors for a product bound. -/
def ProductBound [Fintype ι] [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℝ) (C : ℝ) : Prop :=
  ∃ (τ₁ : Matrix ι ι ℝ) (τ₂ : Matrix κ κ ℝ), τ₁.PosSemidef ∧ τ₁.trace = 1 ∧
    τ₂.PosSemidef ∧ τ₂.trace = 1 ∧ ρ ≤ C • (τ₁ ⊗ₖ τ₂)

variable [Fintype ι] [Fintype κ] {ρ : Matrix (ι × κ) (ι × κ) ℝ} {C δ : ℝ}

theorem ProductBound.one_le (h : ProductBound ρ C) (hr : ρ.trace = 1) : 1 ≤ C := by
  obtain ⟨_, _, _, ht₁, _, ht₂, hdom⟩ := h
  have ht := (Matrix.le_iff.mp hdom).trace_nonneg
  simpa only [trace_sub, trace_smul, trace_kronecker, hr, ht₁, ht₂, smul_eq_mul,
    mul_one, sub_nonneg] using ht

theorem ProductBound.mono (h : ProductBound ρ C) {C' : ℝ} (hc : C ≤ C') :
    ProductBound ρ C' := by
  obtain ⟨A, B, ha, hta, hb, htb, hdom⟩ := h
  refine ⟨A, B, ha, hta, hb, htb, hdom.trans ?_⟩
  rw [Matrix.le_iff, ← sub_smul]
  exact (ha.kronecker hb).smul (sub_nonneg.mpr hc)

variable [DecidableEq ι] [DecidableEq κ]

theorem ProductBound.info_le (h : ProductBound ρ C) (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) :
    info ρ ≤ Real.log C := by
  have hc := h.one_le hr
  obtain ⟨_, _, h₁, ht₁, h₂, ht₂, hdom⟩ := h
  exact info_le_log hρ hr h₁ ht₁ h₂ ht₂ hc hdom

theorem ProductBound.info_le_quarter (h : ProductBound ρ C) (hρ : ρ.PosSemidef)
    (hr : ρ.trace = 1) (hδ : 0 ≤ δ)
    (hclose : ∀ X, |((ρ - product ρ) * X).trace| ≤ δ * ‖X‖) :
    info ρ ≤ (5 + 2 * Real.sqrt C + C / 4) * δ ^ (1 / 4 : ℝ) := by
  have hc := h.one_le hr
  obtain ⟨_, _, h₁, ht₁, h₂, ht₂, hdom⟩ := h
  exact info_le_of_close hρ hr h₁ ht₁ h₂ ht₂ hc hdom hδ hclose

end

/-- The alphabets, their dimensions, and both dominating factors may change
at every index. The product bound must hold with the same constant. -/
theorem tendsto_info_of_close {α : Type*} {l : Filter α} {I J : α → Type*}
    [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    {ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ} {δ : α → ℝ} {C : ℝ}
    (hδ : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ n in l, (ρ n).PosSemidef ∧ (ρ n).trace = 1 ∧ ProductBound (ρ n) C ∧
      0 ≤ δ n ∧ ∀ X, |((ρ n - product (ρ n)) * X).trace| ≤ δ n * ‖X‖) :
    Tendsto (fun n => info (ρ n)) l (𝓝 0) := by
  refine squeeze_zero' (h.mono fun _ hn => info_nonneg hn.1 hn.2.1)
    (h.mono fun _ hn => hn.2.2.1.info_le_quarter hn.1 hn.2.1 hn.2.2.2.1 hn.2.2.2.2) ?_
  have ht := (hδ.rpow_const (p := (1 / 4 : ℝ)) (Or.inr (by positivity))).const_mul
    (5 + 2 * Real.sqrt C + C / 4)
  rwa [Real.zero_rpow (by norm_num), mul_zero] at ht

end UniqueCFT.Entropy.Mutual
end
