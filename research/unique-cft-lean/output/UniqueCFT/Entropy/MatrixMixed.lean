module

public import UniqueCFT.Entropy.MatrixRecordRestriction

/-!
# A quantum subsystem and a measured subsystem on each side

The joint matrix keeps its original basis labels. Reading the selected
coordinates erases exactly the entries between different record values.
This channel preserves products and the same product domination constant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder

variable {U V A B L R : Type*} [DecidableEq L] [DecidableEq R]

/-- Read just the second coordinate selected by a factorization. -/
def readOn (e : U ≃ A × L) (M : Matrix U U ℝ) : Matrix U U ℝ :=
  Matrix.reindex e.symm e.symm (readRight (Matrix.reindex e e M))

theorem readOn_apply (e : U ≃ A × L) (M : Matrix U U ℝ) (i j : U) :
    readOn e M i j = if (e i).2 = (e j).2 then M i j else 0 := by
  change readRight (Matrix.reindex e e M) ((e i).1, (e i).2) ((e j).1, (e j).2) = _
  rw [readRight_apply]
  simp [Matrix.reindex_apply]

theorem readOn_sub (e : U ≃ A × L) (M N : Matrix U U ℝ) :
    readOn e (M - N) = readOn e M - readOn e N := by
  ext i j
  by_cases h : (e i).2 = (e j).2 <;> simp [readOn_apply, h]

/-- Read a possibly different coordinate on each side. -/
def readPair (e : U ≃ A × L) (f : V ≃ B × R) (M : Matrix (U × V) (U × V) ℝ) :
    Matrix (U × V) (U × V) ℝ :=
  readOn (regroup e f) M

theorem readPair_apply (e : U ≃ A × L) (f : V ≃ B × R) (M : Matrix (U × V) (U × V) ℝ)
    (i j : U) (k l : V) :
    readPair e f M (i, k) (j, l) =
      if (e i).2 = (e j).2 ∧ (f k).2 = (f l).2 then M (i, k) (j, l) else 0 := by
  rw [readPair, readOn_apply]
  exact if_congr (Prod.mk.injEq _ _ _ _).to_iff rfl rfl

theorem readPair_smul_product (e : U ≃ A × L) (f : V ≃ B × R)
    (C : ℝ) (P : Matrix U U ℝ) (Q : Matrix V V ℝ) :
    readPair e f (C • (P ⊗ₖ Q)) = C • (readOn e P ⊗ₖ readOn f Q) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : (e i).2 = (e j).2 <;> by_cases h' : (f k).2 = (f l).2 <;>
    simp [readPair_apply, readOn_apply, Matrix.kroneckerMap_apply, h, h']

theorem traceRight_readPair [Fintype V] (e : U ≃ A × L) (f : V ≃ B × R)
    (M : Matrix (U × V) (U × V) ℝ) :
    traceRight (readPair e f M) = readOn e (traceRight M) := by
  ext i j
  by_cases h : (e i).2 = (e j).2 <;> simp [traceRight_apply, readPair_apply, readOn_apply, h]

theorem traceLeft_readPair [Fintype U] (e : U ≃ A × L) (f : V ≃ B × R)
    (M : Matrix (U × V) (U × V) ℝ) :
    traceLeft (readPair e f M) = readOn f (traceLeft M) := by
  ext i j
  by_cases h : (f i).2 = (f j).2 <;> simp [traceLeft_apply, readPair_apply, readOn_apply, h]

@[simp] theorem trace_readOn [Fintype U] (e : U ≃ A × L) (M : Matrix U U ℝ) :
    (readOn e M).trace = M.trace := by
  simp [Matrix.trace, readOn_apply]

@[simp] theorem trace_readPair [Fintype U] [Fintype V] (e : U ≃ A × L) (f : V ≃ B × R)
    (M : Matrix (U × V) (U × V) ℝ) : (readPair e f M).trace = M.trace :=
  trace_readOn _ _

variable [Fintype A] [DecidableEq A] [Fintype L] [Fintype B] [DecidableEq B] [Fintype R]

theorem readOn_posSemidef (e : U ≃ A × L) {M : Matrix U U ℝ} (h : M.PosSemidef) :
    (readOn e M).PosSemidef :=
  (readRight_posSemidef (h.submatrix e.symm)).submatrix e

theorem readPair_posSemidef (e : U ≃ A × L) (f : V ≃ B × R)
    {M : Matrix (U × V) (U × V) ℝ} (h : M.PosSemidef) :
    (readPair e f M).PosSemidef := readOn_posSemidef _ h

theorem ProductBound.readPair [Fintype U] [Fintype V]
    {M : Matrix (U × V) (U × V) ℝ} {C : ℝ} (h : ProductBound M C)
    (e : U ≃ A × L) (f : V ≃ B × R) :
    ProductBound (readPair e f M) C := by
  obtain ⟨P, Q, hP, htP, hQ, htQ, hdom⟩ := h
  refine ⟨readOn e P, readOn f Q, readOn_posSemidef _ hP, (trace_readOn _ _).trans htP,
    readOn_posSemidef _ hQ, (trace_readOn _ _).trans htQ, ?_⟩
  rw [Matrix.le_iff, ← readPair_smul_product, Mutual.readPair, Mutual.readPair, ← readOn_sub]
  exact readOn_posSemidef _ (Matrix.le_iff.mp hdom)

end UniqueCFT.Entropy.Mutual
end
