module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Real finite-dimensional density matrices for the square-root spin state.
The entropy uses the real roots of the characteristic polynomial, counted
with multiplicity. On positive matrices these are the spectral eigenvalues. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Partial trace over the first factor. -/
def traceLeft (A : Matrix (ι × κ) (ι × κ) ℝ) : Matrix κ κ ℝ :=
  .of fun i j => ∑ k, A (k, i) (k, j)

/-- Partial trace over the second factor. -/
def traceRight (A : Matrix (ι × κ) (ι × κ) ℝ) : Matrix ι ι ℝ :=
  .of fun i j => ∑ k, A (i, k) (j, k)

omit [Fintype κ] in
theorem traceLeft_apply (A : Matrix (ι × κ) (ι × κ) ℝ) (i j : κ) :
    traceLeft A i j = ∑ k, A (k, i) (k, j) := rfl

omit [Fintype ι] in
theorem traceRight_apply (A : Matrix (ι × κ) (ι × κ) ℝ) (i j : ι) :
    traceRight A i j = ∑ k, A (i, k) (j, k) := rfl

omit [Fintype κ] in
theorem traceLeft_posSemidef {A : Matrix (ι × κ) (ι × κ) ℝ} (h : A.PosSemidef) :
    (traceLeft A).PosSemidef := by
  have he : traceLeft A = ∑ k : ι, A.submatrix (Prod.mk k) (Prod.mk k) := by
    ext i j
    simp [traceLeft_apply, Matrix.sum_apply]
  rw [he]
  exact posSemidef_sum _ fun _ _ => h.submatrix _

omit [Fintype ι] in
theorem traceRight_posSemidef {A : Matrix (ι × κ) (ι × κ) ℝ} (h : A.PosSemidef) :
    (traceRight A).PosSemidef := by
  have he : traceRight A = ∑ k : κ, A.submatrix (fun i => (i, k)) (fun i => (i, k)) := by
    ext i j
    simp [traceRight_apply, Matrix.sum_apply]
  rw [he]
  exact posSemidef_sum _ fun _ _ => h.submatrix _

@[simp] theorem trace_traceLeft (A : Matrix (ι × κ) (ι × κ) ℝ) :
    (traceLeft A).trace = A.trace := by
  simp only [trace, diag_apply, traceLeft_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

@[simp] theorem trace_traceRight (A : Matrix (ι × κ) (ι × κ) ℝ) :
    (traceRight A).trace = A.trace := by
  simp only [trace, diag_apply, traceRight_apply, Fintype.sum_prod_type]

variable [DecidableEq ι] [DecidableEq κ]

/-- The von Neumann entropy of a real positive semidefinite matrix.
A zero eigenvalue contributes zero. -/
def entropy (A : Matrix ι ι ℝ) : ℝ :=
  -(A.charpoly.roots.map (fun x => x * Real.log x)).sum

@[simp] theorem entropy_reindex (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    entropy (Matrix.reindex e e A) = entropy A := by
  rw [entropy, charpoly_reindex, entropy]

theorem entropy_eq {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    entropy A = -∑ i, h.eigenvalues i * Real.log (h.eigenvalues i) := by
  rw [entropy, h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

theorem trace_eq {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    A.trace = ∑ i, h.eigenvalues i := by
  simpa using h.trace_eq_sum_eigenvalues

end UniqueCFT.Entropy
end
