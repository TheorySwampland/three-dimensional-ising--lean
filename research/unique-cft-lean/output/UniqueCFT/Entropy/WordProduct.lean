module

public import UniqueCFT.Entropy.WordMatrixUnit
public import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Product of commuting matrix factors

All of the von Neumann join is spanned by products. Indeed the coefficients
obtained from the matrix units of one factor lie in the other by relative
closure. Matrix simplicity then gives a faithful product chart.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F E : VonNeumannAlgebra H} {m n : ℕ}

namespace Chart

variable (e : Chart F m) (f : Chart E n) (h : Apart F E)

theorem rep_mem (a : Matrix (Fin m) (Fin m) ℂ) : e.rep a ∈ F := (e a).property

theorem rep_commute (h : Apart F E) (a : Matrix (Fin m) (Fin m) ℂ)
    (b : Matrix (Fin n) (Fin n) ℂ) : Commute (e.rep a) (f.rep b) :=
  VonNeumannAlgebra.mem_commutant_iff.mp (h.symm (f.rep_mem b)) _ (e.rep_mem a)

def productRep (h : Apart F E) :
    (Matrix (Fin m) (Fin m) ℂ ⊗[ℂ] Matrix (Fin n) (Fin n) ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toAlgHom := _root_.Algebra.TensorProduct.lift e.rep.toAlgHom f.rep.toAlgHom (e.rep_commute f h)
  map_star' z := by
    let ρ := _root_.Algebra.TensorProduct.lift e.rep.toAlgHom f.rep.toAlgHom (e.rep_commute f h)
    change ρ (star z) = star (ρ z)
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
    | tmul a b =>
      rw [TensorProduct.star_tmul]
      change e.rep (star a) * f.rep (star b) = star (e.rep a * f.rep b)
      rw [star_mul, ← map_star, ← map_star]
      exact e.rep_commute f h _ _

theorem productRep_tmul (a : Matrix (Fin m) (Fin m) ℂ) (b : Matrix (Fin n) (Fin n) ℂ) :
    e.productRep f h (a ⊗ₜ[ℂ] b) = e.rep a * f.rep b := rfl

theorem productRep_mem (z : Matrix (Fin m) (Fin m) ℂ ⊗[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    e.productRep f h z ∈ join F E := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [productRep_tmul]
    exact mul_mem (le_join_left _ _ (e.rep_mem a)) (le_join_right _ _ (f.rep_mem b))
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

include e h in
theorem coefficient_in_partner (hm : m ≠ 0) {x : H →L[ℂ] H}
    (hx : x ∈ join F E) (i j : Fin m) : e.coefficient x i j ∈ E := by
  have hf : Factor F := ⟨m, hm, ⟨e⟩⟩
  have hh := e.coefficient_mem (le_join_left F E) hx i j
  rw [join_comm F E, show meet (join E F) F.commutant = E from hf.closedOver h.symm] at hh
  exact hh

theorem productRep_onto (hm : m ≠ 0) {x : H →L[ℂ] H} (hx : x ∈ join F E) :
    ∃ z, e.productRep f h z = x := by
  let b : Fin m → Fin m → E.toStarSubalgebra :=
    fun i j => ⟨e.coefficient x i j, e.coefficient_in_partner h hm hx i j⟩
  refine ⟨∑ i, ∑ j, Matrix.single i j 1 ⊗ₜ[ℂ] f.symm (b i j), ?_⟩
  simp only [map_sum, productRep_tmul]
  refine Eq.trans ?_ (e.reconstruct x)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : f.rep (f.symm (b i j)) = e.coefficient x i j :=
    congrArg (fun a : E.toStarSubalgebra => a.val) (f.apply_symm_apply (b i j))
  rw [he]
  rfl

end Chart

theorem Factor.join_factor [Nontrivial H] (hf : Factor F) (he : Factor E)
    (h : Apart F E) : Factor (join F E) := by
  obtain ⟨m, hm, ⟨e⟩⟩ := hf
  obtain ⟨n, hn, ⟨f⟩⟩ := he
  let p := (Chart.productRep e f h).codRestrict (join F E).toStarSubalgebra
    (Chart.productRep_mem e f h)
  let k := (Matrix.kroneckerStarAlgEquiv (Fin m) (Fin n) ℂ).trans
    (Matrix.reindexStarAlgEquiv ℂ ℂ finProdFinEquiv)
  let q := p.comp k.symm.toStarAlgHom
  have hmn := Nat.mul_ne_zero hm hn
  let : NeZero (m*n) := ⟨hmn⟩
  refine ⟨m*n, hmn, ⟨StarAlgEquiv.ofBijective q ⟨?_, ?_⟩⟩⟩
  · exact q.toAlgHom.toRingHom.injective
  · intro x
    obtain ⟨z, hz⟩ := Chart.productRep_onto e f h hm (x := x.val) x.property
    refine ⟨k z, ?_⟩
    change p (k.symm (k z)) = x
    rw [k.symm_apply_apply]
    exact Subtype.ext hz

end UniqueCFT.Entropy.PulseWord.Algebra
end
