module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSparse
import Mathlib.Data.Fintype.EquivFin

/-! In dimension zero every atom is already balanced. Give each
atom its own row, including atoms whose original weight is zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

theorem sparse_subsingleton (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] : Sparse E := by
  refine ⟨1,0,le_rfl,?_⟩
  intro ι _ d n z v w _ _ hw _
  let e := Fintype.equivFin ι
  let u (j : Fin (Fintype.card ι)) (i : ι) := if e i = j then w i else 0
  have hc (r : ι → ℝ) : cost d n z v r = 0 := by
    have hf (k : ℕ) : flow z v r k = 0 := Subsingleton.elim _ _
    simp [cost,hf]
  refine ⟨Fintype.card ι,u,?_,?_,?_,fun _ => Subsingleton.elim _ _,?_⟩
  · intro j i
    exact ite_nonneg (hw i) le_rfl
  · intro i
    simp [u]
  · intro j
    apply Finset.card_le_one.mpr
    intro i hi k hk
    have he (t : ι) (ht : u j t ≠ 0) : e t = j :=
      by_contra fun h => ht (ite_eq_right h)
    exact e.injective ((he i (mem_filter.mp hi).2).trans (he k (mem_filter.mp hk).2).symm)
  simp [hc]

end UniqueCFT.Rigidity.Velocity.Circuit
end
