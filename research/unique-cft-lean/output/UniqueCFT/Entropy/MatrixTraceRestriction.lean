module

public import UniqueCFT.Entropy.MatrixRestriction
public import UniqueCFT.Entropy.MatrixRecord
import Mathlib.Tactic.Positivity

/-!
# Trace estimates under subsystem restriction

The adjoint of restriction lifts a test matrix by tensoring with the
identity and permuting coordinates. Its Euclidean operator norm does not
increase. This controls trace-distance tests without a dimension factor.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix WithLp
open scoped Kronecker Matrix.Norms.L2Operator

variable {A S K : Type*} [Fintype A] [Fintype S] [Fintype K]

theorem sq_mulVec_le [DecidableEq S] (X : Matrix S S ℝ) (v : S → ℝ) :
    ∑ i, (X *ᵥ v) i ^ 2 ≤ ‖X‖ ^ 2 * ∑ i, v i ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.l2_opNorm_mulVec X (toLp 2 v)) 2
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq] at h
  exact h

theorem trace_reindex_mul (e : A ≃ S) (M : Matrix A A ℝ) (X : Matrix S S ℝ) :
    (Matrix.reindex e e M * X).trace = (M * Matrix.reindex e.symm e.symm X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  refine Fintype.sum_equiv e.symm _ _ fun i => Fintype.sum_equiv e.symm _ _ fun j => ?_
  simp only [Equiv.apply_symm_apply]

variable [DecidableEq K]

private theorem lift_mulVec (e : A ≃ S × K) (X : Matrix S S ℝ) (v : A → ℝ) (s : S) (k : K) :
    (Matrix.reindex e.symm e.symm (X ⊗ₖ (1 : Matrix K K ℝ)) *ᵥ v) (e.symm (s,k)) =
      (X *ᵥ (fun i => v (e.symm (i,k)))) s := by
  rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, ite_mul]

variable [DecidableEq A] [DecidableEq S]

/-- The test lifted to a larger joint space has the same bound on each
orthogonal slice of the discarded factor. -/
theorem norm_lift_le (e : A ≃ S × K) (X : Matrix S S ℝ) :
    ‖Matrix.reindex e.symm e.symm (X ⊗ₖ (1 : Matrix K K ℝ))‖ ≤ ‖X‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    mul_pow, EuclideanSpace.real_norm_sq_eq]
  change ∑ a, (Matrix.reindex e.symm e.symm (X ⊗ₖ (1 : Matrix K K ℝ)) *ᵥ (⇑v)) a ^ 2 ≤
    ‖X‖ ^ 2 * ∑ a, v a ^ 2
  rw [← e.symm.sum_comp, ← e.symm.sum_comp (fun a => v a ^ 2),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [lift_mulVec]
  exact sq_mulVec_le X (fun i => v (e.symm (i,k)))

theorem traceRight_reindex_close (e : A ≃ S × K) {M : Matrix A A ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ X, |(M * X).trace| ≤ δ * ‖X‖) (X : Matrix S S ℝ) :
    |(traceRight (Matrix.reindex e e M) * X).trace| ≤ δ * ‖X‖ := by
  rw [← trace_mul_kronecker_one, trace_reindex_mul]
  exact (h _).trans (mul_le_mul_of_nonneg_left (norm_lift_le e X) hδ)

end UniqueCFT.Entropy.Mutual
end
