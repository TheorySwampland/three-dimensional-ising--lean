module

public import UniqueCFT.Entropy.WordProduct
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The matrix size of a join is determined by its two commuting
factors, independently of any diagonalization of the state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {m n k : ℕ}

include H in
theorem same_size (e : Chart A m) (f : Chart A n) : m = n := by
  have h := ((e.trans f.symm).toAlgEquiv.toLinearEquiv.finrank_eq)
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by simpa only [sq] using h)

variable (e : Chart A m) (f : Chart B n)

include e f in
theorem join_size [Nontrivial H] (g : Chart (join A B) k)
    (hm : m ≠ 0) (hn : n ≠ 0) (hab : Apart A B) : k = m*n := by
  let P := (e.productRep f hab).codRestrict (join A B).toStarSubalgebra
    (e.productRep_mem f hab)
  let e₀ := (Matrix.kroneckerStarAlgEquiv (Fin m) (Fin n) ℂ).trans
    (Matrix.reindexStarAlgEquiv ℂ ℂ finProdFinEquiv)
  let q := P.comp e₀.symm.toStarAlgHom
  let : NeZero (m*n) := ⟨Nat.mul_ne_zero hm hn⟩
  refine same_size g (StarAlgEquiv.ofBijective q ⟨q.toAlgHom.toRingHom.injective, ?_⟩)
  intro X
  obtain ⟨z,hz⟩ := e.productRep_onto f hab hm (x := X.val) X.property
  refine ⟨e₀ z, ?_⟩
  change P (e₀.symm (e₀ z)) = X
  rw [e₀.symm_apply_apply]
  exact Subtype.ext hz

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
