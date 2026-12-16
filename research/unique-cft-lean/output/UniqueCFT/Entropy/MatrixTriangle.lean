module

public import UniqueCFT.Entropy.SSA
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# Finite purification and the entropy triangle inequality

Reshaping a purification isolates the second factor and its purifying
environment. The two complementary Gram matrices have equal entropy,
including when the dimensions differ or the state has a kernel.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Passing between the two rectangular Gram matrices only adds or
removes zero eigenvalues. -/
theorem entropy_mul_comm (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) :
    entropy (A * B) = entropy (B * A) := by
  let f : ℝ → ℝ := fun x => x * Real.log x
  have h := congrArg (fun p : Polynomial ℝ => -(p.roots.map f).sum)
    (Matrix.charpoly_mul_comm' A B)
  have hid (n : ℕ) (p : Polynomial ℝ) (hp : p ≠ 0) :
      -(((Polynomial.X ^ n * p).roots.map f).sum) = -(p.roots.map f).sum := by
    rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp),
      Polynomial.roots_X_pow, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
      Multiset.sum_nsmul]
    simp [f]
  exact (hid _ _ (A * B).charpoly_monic.ne_zero).symm.trans
    (h.trans (hid _ _ (B * A).charpoly_monic.ne_zero))

open scoped MatrixOrder in
private theorem gram_factor {A : Matrix ι ι ℝ} (h : A.PosSemidef) :
    ∃ C : Matrix ι ι ℝ, C * Cᴴ = A := by
  refine ⟨CFC.sqrt A, ?_⟩
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self A h.nonneg]

/-- The purifying environment can be taken to have dimension equal to
that of the joint state. This gives both complementary entropy identities
without choosing or comparing ordered eigenbases. -/
theorem exists_purified_complement {A : Matrix (ι × κ) (ι × κ) ℝ}
    (h : A.PosSemidef) (ht : A.trace = 1) :
    ∃ P : Matrix (κ × (ι × κ)) (κ × (ι × κ)) ℝ,
      P.PosSemidef ∧ P.trace = 1 ∧ traceRight P = traceLeft A ∧
      entropy P = entropy (traceRight A) ∧ entropy (traceLeft P) = entropy A := by
  obtain ⟨C, hC⟩ := gram_factor h
  let D : Matrix ι (κ × (ι × κ)) ℝ := Matrix.of fun i p => C (i, p.1) p.2
  have hD : D * Dᴴ = traceRight A := by
    rw [← hC]
    ext i j
    simp only [traceRight_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, D, Matrix.of_apply]
  have hR : traceRight (Dᴴ * D) = traceLeft A := by
    rw [← hC]
    ext i j
    simp only [traceRight_apply, traceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, D, Matrix.of_apply]
    exact Finset.sum_comm
  have hL : traceLeft (Dᴴ * D) = Cᴴ * C := by
    ext i j
    simp only [traceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, D, Matrix.of_apply]
    exact Finset.sum_comm
  refine ⟨Dᴴ * D, Matrix.posSemidef_conjTranspose_mul_self D, ?_, hR, ?_, ?_⟩
  · rw [Matrix.trace_mul_comm, hD, trace_traceRight, ht]
  · rw [entropy_mul_comm, hD]
  · rw [hL, entropy_mul_comm, hC]

/-- Araki-Lieb bounds the change in entropy when one factor is removed. -/
theorem entropy_triangle {A : Matrix (ι × κ) (ι × κ) ℝ} (h : A.PosSemidef) (ht : A.trace = 1) :
    |entropy A - entropy (traceRight A)| ≤ entropy (traceLeft A) := by
  obtain ⟨P, hP, hPt, hR, hE, hL⟩ := exists_purified_complement h ht
  have hp := subadditivity hP hPt
  rw [hR, hL, hE] at hp
  exact abs_sub_le_iff.mpr ⟨by linarith [subadditivity h ht], by linarith⟩

end UniqueCFT.Entropy
end
