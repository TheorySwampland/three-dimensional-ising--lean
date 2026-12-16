module

public import UniqueCFT.Entropy.SSA.Definition

/-! Partial trace as the adjoint of tensoring a test matrix with the identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix

open scoped Kronecker

variable {ι κ τ : Type*}

section
variable [Fintype ι] [Fintype κ]

theorem trace_reindex (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    (Matrix.reindex e e A).trace = A.trace :=
  e.symm.sum_comp (fun i => A i i)

theorem trace_mul_kronecker_one [DecidableEq κ]
    (A : Matrix (ι × κ) (ι × κ) ℝ) (X : Matrix ι ι ℝ) :
    (A * (X ⊗ₖ (1 : Matrix κ κ ℝ))).trace = (traceRight A * X).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, traceRight_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp [mul_ite]

theorem traceLeft_one_kronecker_mul [DecidableEq ι]
    (X : Matrix κ κ ℝ) (A : Matrix (ι × κ) (ι × κ) ℝ) :
    traceLeft (((1 : Matrix ι ι ℝ) ⊗ₖ X) * A) = X * traceLeft A := by
  ext i j
  simp only [traceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k a => X i k * A (a, k) (a, j))]
  simp [ite_mul]

theorem traceLeft_mul_one_kronecker [DecidableEq ι]
    (A : Matrix (ι × κ) (ι × κ) ℝ) (X : Matrix κ κ ℝ) :
    traceLeft (A * ((1 : Matrix ι ι ℝ) ⊗ₖ X)) = traceLeft A * X := by
  ext i j
  simp only [traceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k a => A (a, i) (a, k) * X k j)]
  simp [ite_mul, mul_ite]
end

namespace SSA

/-- Trace over the last factor with right-associated input indices. -/
def reduce [Fintype τ] (A : Matrix (ι × κ × τ) (ι × κ × τ) ℝ) :
    Matrix (ι × κ) (ι × κ) ℝ :=
  traceRight (Matrix.reindex (Equiv.prodAssoc ι κ τ).symm (Equiv.prodAssoc ι κ τ).symm A)

/-- Dual inclusion of test matrices on the first two factors. -/
def extend (τ : Type*) [DecidableEq τ] (X : Matrix (ι × κ) (ι × κ) ℝ) :
    Matrix (ι × κ × τ) (ι × κ × τ) ℝ :=
  Matrix.reindex (Equiv.prodAssoc ι κ τ) (Equiv.prodAssoc ι κ τ) (X ⊗ₖ (1 : Matrix τ τ ℝ))

theorem reduce_posSemidef [Fintype τ] {A : Matrix (ι × κ × τ) (ι × κ × τ) ℝ}
    (h : A.PosSemidef) : (reduce A).PosSemidef :=
  traceRight_posSemidef (h.submatrix (Equiv.prodAssoc ι κ τ))

theorem reduce_one_kronecker [DecidableEq ι] [Fintype τ]
    (T : Matrix (κ × τ) (κ × τ) ℝ) :
    reduce ((1 : Matrix ι ι ℝ) ⊗ₖ T) = (1 : Matrix ι ι ℝ) ⊗ₖ traceRight T := by
  ext i j
  simp [reduce, traceRight_apply, reindex_apply, kroneckerMap_apply, Finset.mul_sum]

theorem extend_transpose [DecidableEq τ] (X : Matrix (ι × κ) (ι × κ) ℝ) :
    (extend τ X)ᵀ = extend τ Xᵀ := by
  rw [extend, transpose_reindex, ← kroneckerMap_transpose, transpose_one, extend]

variable [Fintype ι] [Fintype κ] [Fintype τ]

theorem trace_reduce (A : Matrix (ι × κ × τ) (ι × κ × τ) ℝ) :
    (reduce A).trace = A.trace := by
  rw [reduce, trace_traceRight, trace_reindex]

omit [Fintype κ] in
theorem traceLeft_reduce (A : Matrix (ι × κ × τ) (ι × κ × τ) ℝ) :
    traceLeft (reduce A) = traceRight (traceLeft A) := by
  ext i j
  exact Finset.sum_comm (f := fun k l => A (k, i, l) (k, j, l))

variable [DecidableEq τ]

theorem extend_mul (X Y : Matrix (ι × κ) (ι × κ) ℝ) :
    extend τ X * extend τ Y = extend τ (X * Y) := by
  simp only [extend, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

theorem trace_mul_extend (A : Matrix (ι × κ × τ) (ι × κ × τ) ℝ)
    (X : Matrix (ι × κ) (ι × κ) ℝ) :
    (A * extend τ X).trace = (reduce A * X).trace := by
  rw [reduce, ← trace_mul_kronecker_one, ← trace_reindex (Equiv.prodAssoc ι κ τ).symm]
  simp only [extend, reindex_apply, ← submatrix_mul_equiv _ _ _
    (Equiv.prodAssoc ι κ τ), submatrix_submatrix, Equiv.symm_symm,
    Equiv.symm_comp_self, submatrix_id_id]

end SSA

end UniqueCFT.Entropy
end
