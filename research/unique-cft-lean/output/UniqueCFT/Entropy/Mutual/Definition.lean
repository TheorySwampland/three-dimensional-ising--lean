module

public import UniqueCFT.Entropy.SSA.Definition
public import Mathlib.Analysis.Matrix.Order

/-! Mutual information and the product of perturbed marginals.

A bound by a product state need not use the true marginals. Mixing each
marginal with the corresponding dominating factor gives a normalized
reference state that dominates both the joint state and a fixed multiple
of the true product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder

variable {ι κ : Type*}

section
variable {A B : Matrix ι ι ℝ} {ε c : ℝ}

/-- A convex mixture at parameter `ε`. -/
def mix (A B : Matrix ι ι ℝ) (ε : ℝ) := (1 - ε) • A + ε • B

theorem mix_posSemidef (hA : A.PosSemidef) (hB : B.PosSemidef) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (mix A B ε).PosSemidef :=
  (hA.smul (sub_nonneg.mpr hε')).add (hB.smul hε)

theorem trace_mix [Fintype ι] (hA : A.trace = 1) (hB : B.trace = 1) :
    (mix A B ε).trace = 1 := by
  simp [mix, trace_add, trace_smul, hA, hB]

theorem smul_le (h : A ≤ B) (hc : 0 ≤ c) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul hc

theorem mix_tensor_lower {M N : Matrix κ κ ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (1 - ε) ^ 2 • (A ⊗ₖ M) ≤ mix A B ε ⊗ₖ mix M N ε := by
  have hh := (hB.smul hε).kronecker (mix_posSemidef hM hN hε hε')
  have hk := (hA.smul (sub_nonneg.mpr hε')).kronecker (hN.smul hε)
  rw [mix, add_kronecker]
  refine le_add_of_le_of_nonneg ?_ hh.nonneg
  rw [mix, kronecker_add]
  refine le_add_of_le_of_nonneg ?_ hk.nonneg
  rw [smul_kronecker, kronecker_smul, smul_smul, sq]

end

variable [Fintype ι] [Fintype κ]
  {ρ : Matrix (ι × κ) (ι × κ) ℝ} {τ₁ : Matrix ι ι ℝ} {τ₂ : Matrix κ κ ℝ} {ε C : ℝ}

/-- Tensor product of the two actual marginals. -/
def product (ρ : Matrix (ι × κ) (ι × κ) ℝ) := traceRight ρ ⊗ₖ traceLeft ρ

/-- Tensor product after mixing each marginal separately. -/
def reference (ρ : Matrix (ι × κ) (ι × κ) ℝ) (τ₁ : Matrix ι ι ℝ)
    (τ₂ : Matrix κ κ ℝ) (ε : ℝ) :=
  mix (traceRight ρ) τ₁ ε ⊗ₖ mix (traceLeft ρ) τ₂ ε

theorem product_posSemidef (hρ : ρ.PosSemidef) : (product ρ).PosSemidef :=
  (traceRight_posSemidef hρ).kronecker (traceLeft_posSemidef hρ)

theorem trace_product (hρ : ρ.trace = 1) : (product ρ).trace = 1 := by
  simp [product, trace_kronecker, hρ]

theorem reference_posSemidef (hρ : ρ.PosSemidef) (h₁ : τ₁.PosSemidef) (h₂ : τ₂.PosSemidef)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) : (reference ρ τ₁ τ₂ ε).PosSemidef :=
  (mix_posSemidef (traceRight_posSemidef hρ) h₁ hε hε').kronecker
    (mix_posSemidef (traceLeft_posSemidef hρ) h₂ hε hε')

theorem trace_reference (hρ : ρ.trace = 1) (h₁ : τ₁.trace = 1) (h₂ : τ₂.trace = 1) :
    (reference ρ τ₁ τ₂ ε).trace = 1 := by
  rw [reference, trace_kronecker, trace_mix ((trace_traceRight ρ).trans hρ) h₁,
    trace_mix ((trace_traceLeft ρ).trans hρ) h₂, one_mul]

theorem product_le_reference (hρ : ρ.PosSemidef) (h₁ : τ₁.PosSemidef) (h₂ : τ₂.PosSemidef)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (1 - ε) ^ 2 • product ρ ≤ reference ρ τ₁ τ₂ ε :=
  mix_tensor_lower (traceRight_posSemidef hρ) h₁ (traceLeft_posSemidef hρ) h₂ hε hε'

theorem le_reference (hρ : ρ.PosSemidef) (h₁ : τ₁.PosSemidef) (h₂ : τ₂.PosSemidef)
    (hC : 0 ≤ C) (hdom : ρ ≤ C • (τ₁ ⊗ₖ τ₂)) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ρ ≤ (C / ε ^ 2) • reference ρ τ₁ τ₂ ε := by
  have hh : ε ^ 2 • (τ₁ ⊗ₖ τ₂) ≤ reference ρ τ₁ τ₂ ε := by
    simpa only [reference, mix, sub_sub_cancel, add_comm] using
      (mix_tensor_lower h₁ (traceRight_posSemidef hρ) h₂ (traceLeft_posSemidef hρ)
        (sub_nonneg.mpr hε') (sub_le_self 1 hε.le))
  refine hdom.trans ?_
  have h := smul_le hh (div_nonneg hC (sq_nonneg ε))
  rwa [smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ hε.ne')] at h

/-- Finite mutual information in the entropy convention of the plane state. -/
def info [DecidableEq ι] [DecidableEq κ] (ρ : Matrix (ι × κ) (ι × κ) ℝ) : ℝ :=
  entropy (traceRight ρ) + entropy (traceLeft ρ) - entropy ρ

end UniqueCFT.Entropy.Mutual
end
