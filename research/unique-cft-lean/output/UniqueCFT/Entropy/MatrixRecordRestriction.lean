module

public import UniqueCFT.Entropy.MatrixTraceRestriction

/-! Restriction commutes both with taking the product of marginals
and with reading a coordinate register. Thus the same trace test bound
works on any pair of retained subsystems. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator

variable {A B S T K L : Type*} [Fintype K] [Fintype L]

theorem readRight_restrictBoth [DecidableEq B] [DecidableEq T]
    (e : A ≃ S × K) (f : B ≃ T × L) (ρ : Matrix (A × B) (A × B) ℝ) :
    readRight (restrictBoth e f ρ) = restrictBoth e f (readRight ρ) := by
  ext ⟨i, s⟩ ⟨j, t⟩
  by_cases h : s = t <;> simp [readRight_apply, restrictBoth_apply, h]

theorem traceRight_restrictBoth [Fintype B] [Fintype T]
    (e : A ≃ S × K) (f : B ≃ T × L) (ρ : Matrix (A × B) (A × B) ℝ) :
    traceRight (restrictBoth e f ρ) = traceRight (Matrix.reindex e e (traceRight ρ)) := by
  ext i j
  simp only [traceRight_apply, restrictBoth_apply, Fintype.sum_prod_type,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← f.symm.sum_comp, Fintype.sum_prod_type]

theorem traceLeft_restrictBoth [Fintype A] [Fintype S]
    (e : A ≃ S × K) (f : B ≃ T × L) (ρ : Matrix (A × B) (A × B) ℝ) :
    traceLeft (restrictBoth e f ρ) = traceRight (Matrix.reindex f f (traceLeft ρ)) := by
  ext i j
  simp only [traceLeft_apply, traceRight_apply, restrictBoth_apply, Fintype.sum_prod_type_right,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]

variable [Fintype A] [Fintype B] [Fintype S] [Fintype T]

theorem product_restrictBoth (e : A ≃ S × K) (f : B ≃ T × L)
    (ρ : Matrix (A × B) (A × B) ℝ) :
    product (restrictBoth e f ρ) = restrictBoth e f (product ρ) := by
  rw [product, product, traceRight_restrictBoth, traceLeft_restrictBoth]
  simpa only [one_smul] using
    (restrictBoth_smul_product e f 1 (traceRight ρ) (traceLeft ρ)).symm

theorem ProductBound.swap {ρ : Matrix (A × B) (A × B) ℝ} {C : ℝ}
    (h : ProductBound ρ C) :
    ProductBound (Matrix.reindex (Equiv.prodComm A B) (Equiv.prodComm A B) ρ) C := by
  obtain ⟨P, Q, hP, htP, hQ, htQ, hM⟩ := h
  refine ⟨Q, P, hQ, htQ, hP, htP, Matrix.le_iff.mpr ?_⟩
  have he : C • (Q ⊗ₖ P) - Matrix.reindex (Equiv.prodComm A B) (Equiv.prodComm A B) ρ =
      (C • (P ⊗ₖ Q) - ρ).submatrix Prod.swap Prod.swap := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, mul_comm]
  rw [he]
  exact (Matrix.le_iff.mp hM).submatrix _

variable [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq T]
    [DecidableEq K] [DecidableEq L]

theorem restrictBoth_close (e : A ≃ S × K) (f : B ≃ T × L)
    {ρ : Matrix (A × B) (A × B) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ X, |((ρ - product ρ) * X).trace| ≤ δ * ‖X‖) :
    ∀ X, |((restrictBoth e f ρ - product (restrictBoth e f ρ)) * X).trace| ≤ δ * ‖X‖ := by
  rw [product_restrictBoth, ← restrictBoth_sub]
  exact traceRight_reindex_close (regroup e f) hδ h

end UniqueCFT.Entropy.Mutual
end
