module

public import UniqueCFT.Entropy.Pinned.Block
public import UniqueCFT.Entropy.Mutual.Limit
import Mathlib.Tactic.Linarith

/-!
# A quantum system and a classical register

Read the second tensor factor in its coordinate basis, keeping the first
factor quantum. This channel preserves the first marginal and product
domination with its original constant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped MatrixOrder Kronecker

variable {A S : Type*} [DecidableEq S]

/-- Remove off-diagonal entries between different spin outcomes. -/
def readRight (ρ : Matrix (A × S) (A × S) ℝ) : Matrix (A × S) (A × S) ℝ :=
  Matrix.blockDiagonal fun s => ρ.submatrix (fun a => (a, s)) (fun a => (a, s))

theorem readRight_apply (ρ : Matrix (A × S) (A × S) ℝ) (i j : A) (s t : S) :
    readRight ρ (i, s) (j, t) = if s = t then ρ (i, s) (j, t) else 0 := by
  by_cases h : s = t <;> simp [readRight, Matrix.blockDiagonal_apply', h]

theorem readRight_sub (ρ σ : Matrix (A × S) (A × S) ℝ) :
    readRight (ρ - σ) = readRight ρ - readRight σ := by
  ext ⟨i, s⟩ ⟨j, t⟩
  by_cases h : s = t <;> simp [readRight_apply, h]

theorem readRight_smul_product (C : ℝ) (P : Matrix A A ℝ) (Q : Matrix S S ℝ) :
    readRight (C • (P ⊗ₖ Q)) = C • (P ⊗ₖ Matrix.diagonal Q.diag) := by
  ext ⟨i, s⟩ ⟨j, t⟩
  by_cases h : s = t <;> simp [readRight_apply, h, Matrix.kroneckerMap_apply]

theorem readRight_eq_blocks {ρ : Matrix (A × S) (A × S) ℝ}
    {M : S → Matrix A A ℝ} {p : S → ℝ}
    (h : ∀ s i j, ρ (i, s) (j, s) = p s * M s i j) :
    readRight ρ = Matrix.blockDiagonal fun s => p s • M s := by
  unfold readRight
  exact congrArg Matrix.blockDiagonal (funext fun s => Matrix.ext fun i j => h s i j)

variable [Fintype A] [Fintype S]

omit [Fintype A] in
theorem traceRight_readRight (ρ : Matrix (A × S) (A × S) ℝ) :
    traceRight (readRight ρ) = traceRight ρ := by
  ext i j
  simp [traceRight_apply, readRight_apply]

omit [Fintype S] in
theorem traceLeft_readRight (ρ : Matrix (A × S) (A × S) ℝ) :
    traceLeft (readRight ρ) = Matrix.diagonal (traceLeft ρ).diag := by
  ext s t
  by_cases h : s = t <;> simp [traceLeft_apply, readRight_apply, h]

@[simp] theorem trace_readRight (ρ : Matrix (A × S) (A × S) ℝ) :
    (readRight ρ).trace = ρ.trace := by
  rw [← trace_traceRight, traceRight_readRight, trace_traceRight]

variable [DecidableEq A] {ρ : Matrix (A × S) (A × S) ℝ} {C : ℝ}

theorem readRight_posSemidef (h : ρ.PosSemidef) : (readRight ρ).PosSemidef :=
  Pinned.blocks_posSemidef fun _ => h.submatrix _

theorem ProductBound.readRight (h : ProductBound ρ C) :
    ProductBound (readRight ρ) C := by
  obtain ⟨P, Q, hP, htP, hQ, htQ, hdom⟩ := h
  refine ⟨P, Matrix.diagonal Q.diag, hP, htP,
    Matrix.PosSemidef.diagonal (fun _ => hQ.diag_nonneg), ?_, ?_⟩
  · rw [Matrix.trace_diagonal]
    exact htQ
  · rw [Matrix.le_iff, ← readRight_smul_product, ← readRight_sub]
    exact readRight_posSemidef (Matrix.le_iff.mp hdom)

theorem info_readRight {M : S → Matrix A A ℝ} {p : S → ℝ}
    (h : ∀ s, (M s).PosSemidef) (ht : ∀ s, (M s).trace = 1) (hp : ∀ s, 0 ≤ p s)
    (hb : ∀ s i j, ρ (i, s) (j, s) = p s * M s i j) :
    info (readRight ρ) = entropy (traceRight ρ) - ∑ s, p s * entropy (M s) := by
  have hd : (traceLeft ρ).diag = p := by
    funext s
    simp only [Matrix.diag_apply, traceLeft_apply, hb, ← Finset.mul_sum]
    change p s * (M s).trace = _
    rw [ht, mul_one]
  rw [info, traceRight_readRight, traceLeft_readRight, hd, readRight_eq_blocks hb,
    Pinned.entropy_register h ht hp]
  linarith

end UniqueCFT.Entropy.Mutual
end
