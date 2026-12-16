module

public import UniqueCFT.Entropy.Pinned.Block
public import UniqueCFT.Entropy.Mutual.Definition
import Mathlib.Tactic.Linarith

/-! Data processing for a rank-one orthogonal measurement.

Choose the measured orthonormal basis as coordinates and copy its label
isometrically. Discarding one copy gives the classical register. Strong
subadditivity before discarding it bounds the entropy gain by the
mutual information of the two original quantum systems. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pinned

open Matrix
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def copy (κ : Type*) [DecidableEq κ] : Matrix (κ × κ) κ ℝ :=
  .of fun i j => if i.1 = i.2 then (1 : Matrix κ κ ℝ) i.1 j else 0

private theorem copy_isometry : (copy κ)ᵀ * copy κ = 1 := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, copy, Matrix.one_apply, mul_ite]
  simp [Function.swap, eq_comm]

private theorem copy_entry (M : Matrix κ κ ℝ) (a b c d : κ) :
    (copy κ * M * (copy κ)ᵀ) (a, b) (c, d) =
      if a = b then if c = d then M a c else 0 else 0 := by
  by_cases h : a = b <;> by_cases h' : c = d <;>
    simp [Matrix.mul_apply, copy, h, h', Matrix.one_apply, ite_mul, mul_ite]

private theorem copy_diagonal (M : Matrix κ κ ℝ) :
    traceRight (copy κ * M * (copy κ)ᵀ) = diagonal M.diag := by
  ext i j
  simp [traceRight_apply, copy_entry, diagonal_apply, eq_comm]
  split <;> subst_vars <;> rfl

private def embed (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] :=
  (1 : Matrix ι ι ℝ) ⊗ₖ copy κ

private theorem embed_isometry : (embed ι κ)ᵀ * embed ι κ = 1 := by
  rw [embed, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
    Matrix.one_mul, copy_isometry, one_kronecker_one]

variable (ρ : Matrix (ι × κ) (ι × κ) ℝ)

private theorem embed_entry (i j : ι) (a b c d : κ) :
    (embed ι κ * ρ * (embed ι κ)ᵀ) (i, a, b) (j, c, d) =
      if a = b then if c = d then ρ (i, a) (j, c) else 0 else 0 := by
  by_cases h : a = b <;> by_cases h' : c = d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, copy, embed, kroneckerMap_apply, h, h',
      Matrix.one_apply, ite_mul, mul_ite]

private theorem traceLeft_embed :
    traceLeft (embed ι κ * ρ * (embed ι κ)ᵀ) = copy κ * traceLeft ρ * (copy κ)ᵀ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases h : a = b <;> by_cases h' : c = d <;>
    simp [traceLeft_apply, copy_entry, embed_entry, h, h']

private theorem reduce_embed :
    SSA.reduce (embed ι κ * ρ * (embed ι κ)ᵀ) =
      blockDiagonal fun e => ρ.submatrix (fun i => (i, e)) (fun i => (i, e)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [SSA.reduce, traceRight_apply, reindex_apply, embed_entry, blockDiagonal_apply', eq_comm]
  split <;> subst_vars <;> rfl

variable {ρ} {M : κ → Matrix ι ι ℝ} {p : κ → ℝ}

/-- Gain from reading the second factor in an orthonormal basis. The
matrices `M e` are the normalized conditional states of the first factor. -/
theorem gain_le_info (hρ : ρ.PosSemidef) (h : ∀ e, (M e).PosSemidef)
    (ht : ∀ e, (M e).trace = 1) (hp : ∀ e, 0 ≤ p e)
    (hb : ∀ e i j, ρ (i, e) (j, e) = p e * M e i j) :
    entropy (traceRight ρ) - ∑ e, p e * entropy (M e) ≤ Mutual.info ρ := by
  have hh : (embed ι κ * ρ * (embed ι κ)ᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hρ.mul_mul_conjTranspose_same _
  have hd : (traceLeft ρ).diag = p := by
    funext e
    simp only [diag_apply, traceLeft_apply, hb, ← Finset.mul_sum]
    change p e * (M e).trace = _
    rw [ht, mul_one]
  have hs : (fun e => ρ.submatrix (fun i => (i, e)) (fun i => (i, e))) =
      fun e => p e • M e := by
    funext e
    exact Matrix.ext fun i j => hb e i j
  have hsa := strong_subadditivity hh
  rw [← SSA.reduce, traceLeft_embed, copy_diagonal, hd, reduce_embed, hs,
    entropy_register h ht hp, entropy_isometry _ _ embed_isometry,
    entropy_isometry _ _ copy_isometry] at hsa
  unfold Mutual.info
  linarith

end UniqueCFT.Entropy.Pinned
end
