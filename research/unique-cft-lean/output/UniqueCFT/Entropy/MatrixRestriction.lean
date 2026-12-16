module

public import UniqueCFT.Entropy.Mutual.Limit

/-! Product domination descends to a subsystem of each factor by
regrouping the four tensor factors and taking one partial trace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped MatrixOrder Kronecker

variable {A B S T K L : Type*}

/-- Separate the two factors to be retained from the two discarded ones. -/
def regroup (e : A ≃ S × K) (f : B ≃ T × L) : A × B ≃ (S × T) × K × L :=
  (e.prodCongr f).trans (Equiv.prodProdProdComm _ _ _ _)

variable [Fintype K] [Fintype L]

/-- Discard one subsystem on each side of a bipartition. -/
def restrictBoth (e : A ≃ S × K) (f : B ≃ T × L)
    (ρ : Matrix (A × B) (A × B) ℝ) : Matrix (S × T) (S × T) ℝ :=
  traceRight (Matrix.reindex (regroup e f) (regroup e f) ρ)

theorem restrictBoth_apply (e : A ≃ S × K) (f : B ≃ T × L)
    (ρ : Matrix (A × B) (A × B) ℝ) (i j : S × T) :
    restrictBoth e f ρ i j =
      ∑ z : K × L, ρ (e.symm (i.1, z.1), f.symm (i.2, z.2))
        (e.symm (j.1, z.1), f.symm (j.2, z.2)) := rfl

theorem restrictBoth_sub (e : A ≃ S × K) (f : B ≃ T × L)
    (ρ σ : Matrix (A × B) (A × B) ℝ) :
    restrictBoth e f (ρ - σ) = restrictBoth e f ρ - restrictBoth e f σ := by
  ext i j
  simp only [restrictBoth_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

theorem restrictBoth_smul_product (e : A ≃ S × K) (f : B ≃ T × L)
    (C : ℝ) (P : Matrix A A ℝ) (Q : Matrix B B ℝ) :
    restrictBoth e f (C • (P ⊗ₖ Q)) =
      C • (traceRight (Matrix.reindex e e P) ⊗ₖ traceRight (Matrix.reindex f f Q)) := by
  ext i j
  simp only [restrictBoth_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
    Fintype.sum_prod_type, traceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Finset.sum_mul_sum]
  simp only [Finset.mul_sum]

variable [Fintype A] [Fintype B] [Fintype S] [Fintype T]

theorem ProductBound.restrictBoth {ρ : Matrix (A × B) (A × B) ℝ} {C : ℝ}
    (h : ProductBound ρ C) (e : A ≃ S × K) (f : B ≃ T × L) :
    ProductBound (restrictBoth e f ρ) C := by
  obtain ⟨P, Q, hP, htP, hQ, htQ, hdom⟩ := h
  refine ⟨traceRight (Matrix.reindex e e P), traceRight (Matrix.reindex f f Q),
    traceRight_posSemidef (hP.submatrix e.symm), ?_,
    traceRight_posSemidef (hQ.submatrix f.symm), ?_, ?_⟩
  · rw [trace_traceRight, trace_reindex, htP]
  · rw [trace_traceRight, trace_reindex, htQ]
  · rw [Matrix.le_iff, ← restrictBoth_smul_product, ← restrictBoth_sub]
    exact traceRight_posSemidef ((Matrix.le_iff.mp hdom).submatrix (regroup e f).symm)

end UniqueCFT.Entropy.Mutual
end
