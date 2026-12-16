module

public import UniqueCFT.Entropy.MatrixTriangle
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-! Entropy of a classical register with quantum conditional states.

Orthogonal outcomes give block diagonal density matrices. The entropy of
the register and system splits into the entropy of the register and the
average branch entropy. Zero-probability branches need no exception. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pinned

open Matrix
open SSA

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem entropy_diagonal (d : ι → ℝ) : entropy (diagonal d) = -∑ i, d i * Real.log (d i) := by
  have h : (diagonal d).charpoly.roots = Finset.univ.val.map d := by
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [entropy, h, Multiset.map_map]
  rfl

theorem entropy_isometry (V : Matrix κ ι ℝ) (A : Matrix ι ι ℝ) (h : Vᵀ * V = 1) :
    entropy (V * A * Vᵀ) = entropy A := by
  rw [entropy_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

private theorem entropy_smul_scalar (a x : ℝ) :
    a * x * Real.log (a * x) = a * (x * Real.log x) + a * Real.log a * x := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.log_mul ha hx]
  ring

theorem entropy_smul {A : Matrix ι ι ℝ} (h : A.PosSemidef) (ht : A.trace = 1) (a : ℝ) :
    entropy (a • A) = a * entropy A - a * Real.log a := by
  let D := Resolution.spectral h
  have hs : ∑ i, D.val i = 1 := (trace_eq h.isHermitian).symm.trans ht
  have hf : a • A = D.U * diagonal (a • D.val) * D.Uᵀ := by
    rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, ← D.factor]
  rw [hf, entropy_isometry _ _ D.left, entropy_diagonal, entropy_eq h.isHermitian]
  simp only [Pi.smul_apply, smul_eq_mul, entropy_smul_scalar, Finset.sum_add_distrib,
    ← Finset.mul_sum, hs, mul_one]
  change -(a * (∑ i, D.val i * Real.log (D.val i)) + a * Real.log a) =
    a * (-(∑ i, D.val i * Real.log (D.val i))) - a * Real.log a
  ring

/-- Collect the eigenvectors of the individual blocks without sorting. -/
private def blocks {M : κ → Matrix ι ι ℝ} (D : ∀ k, Resolution (M k)) :
    Resolution (blockDiagonal M) where
  U := blockDiagonal fun k => (D k).U
  val i := (D i.2).val i.1
  nonneg i := (D i.2).nonneg i.1
  left := by
    rw [blockDiagonal_transpose, ← blockDiagonal_mul]
    simp_rw [Resolution.left]
    exact blockDiagonal_one
  right := by
    rw [blockDiagonal_transpose, ← blockDiagonal_mul]
    simp_rw [Resolution.right]
    exact blockDiagonal_one
  factor := by
    rw [← blockDiagonal_diagonal (fun k => (D k).val), blockDiagonal_transpose,
      ← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun k => (D k).factor)

theorem blocks_posSemidef {M : κ → Matrix ι ι ℝ} (h : ∀ k, (M k).PosSemidef) :
    (blockDiagonal M).PosSemidef := by
  let D := blocks (fun k => Resolution.spectral (h k))
  have hd : (diagonal D.val).PosSemidef := .diagonal D.nonneg
  have hh := hd.mul_mul_conjTranspose_same D.U
  rwa [conjTranspose_eq_transpose_of_trivial, ← D.factor] at hh

theorem entropy_blocks {M : κ → Matrix ι ι ℝ} (h : ∀ k, (M k).PosSemidef) :
    entropy (blockDiagonal M) = ∑ k, entropy (M k) := by
  let D := blocks (fun k => Resolution.spectral (h k))
  rw [D.factor, entropy_isometry _ _ D.left, entropy_diagonal, Fintype.sum_prod_type,
    Finset.sum_comm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => (entropy_eq (h k).isHermitian).symm

theorem entropy_register {M : κ → Matrix ι ι ℝ} {p : κ → ℝ}
    (h : ∀ k, (M k).PosSemidef) (ht : ∀ k, (M k).trace = 1) (hp : ∀ k, 0 ≤ p k) :
    entropy (blockDiagonal fun k => p k • M k) =
      entropy (diagonal p) + ∑ k, p k * entropy (M k) := by
  rw [entropy_blocks (fun k => (h k).smul (hp k)), entropy_diagonal]
  simp_rw [fun k => entropy_smul (h k) (ht k) (p k), Finset.sum_sub_distrib]
  rw [sub_eq_add_neg, add_comm]

end UniqueCFT.Entropy.Pinned
end
