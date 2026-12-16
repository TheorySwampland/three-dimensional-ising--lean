module

public import UniqueCFT.Entropy.Pinned.Block
import Mathlib.Tactic.Linarith

/-! The entropy gained from a classical register can only decrease when
part of the observed quantum system is traced away. This finite ensemble
version of data processing follows from strong subadditivity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pinned

open Matrix

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

omit [Fintype ι] in
theorem traceRight_blocks [DecidableEq κ] (M : κ → Matrix ι ι ℝ) :
    traceRight (blockDiagonal M) = ∑ k, M k := by
  ext i j
  simp [traceRight_apply, Matrix.sum_apply]

omit [Fintype κ] in
theorem traceLeft_smul (a : ℝ) (M : Matrix (ι × κ) (ι × κ) ℝ) :
    traceLeft (a • M) = a • traceLeft M := by
  ext i j
  simp [traceLeft_apply, Finset.mul_sum]

omit [Fintype κ] [Fintype τ] in
private theorem traceLeft_blocks [DecidableEq τ] (M : τ → Matrix (ι × κ) (ι × κ) ℝ) :
    traceLeft (Matrix.reindex (Equiv.prodAssoc ι κ τ) (Equiv.prodAssoc ι κ τ)
      (blockDiagonal M)) = blockDiagonal fun e => traceLeft (M e) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : a = b <;>
    simp [traceLeft_apply, reindex_apply, blockDiagonal_apply', h]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

theorem gain_mono {M : τ → Matrix (ι × κ) (ι × κ) ℝ} {p : τ → ℝ}
    (h : ∀ e, (M e).PosSemidef) (ht : ∀ e, (M e).trace = 1) (hp : ∀ e, 0 ≤ p e) :
    entropy (traceLeft (∑ e, p e • M e)) - ∑ e, p e * entropy (traceLeft (M e)) ≤
      entropy (∑ e, p e • M e) - ∑ e, p e * entropy (M e) := by
  let a := Equiv.prodAssoc ι κ τ
  let B := Matrix.reindex a a (blockDiagonal fun e => p e • M e)
  have hb : B.PosSemidef :=
    (blocks_posSemidef fun e => (h e).smul (hp e)).submatrix a.symm
  have hsa : entropy B + entropy (traceLeft (SSA.reduce B)) ≤
      entropy (SSA.reduce B) + entropy (traceLeft B) := by
    rw [SSA.traceLeft_reduce]
    exact strong_subadditivity hb
  have hr : SSA.reduce B = ∑ e, p e • M e :=
    traceRight_blocks (fun e => p e • M e)
  have hl : traceLeft B = blockDiagonal fun e => p e • traceLeft (M e) := by
    unfold B a
    rw [traceLeft_blocks]
    simp only [traceLeft_smul]
  rw [hr, hl, entropy_reindex, entropy_register h ht hp,
    entropy_register (fun e => traceLeft_posSemidef (h e))
      (fun e => (trace_traceLeft _).trans (ht e)) hp] at hsa
  linarith only [hsa]

end UniqueCFT.Entropy.Pinned
end
