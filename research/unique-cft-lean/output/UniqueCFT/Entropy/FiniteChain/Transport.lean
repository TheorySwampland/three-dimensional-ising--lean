module

public import UniqueCFT.Entropy.FiniteChain.Panel

/-! One-way transport between rows. Inclusion of the sample spans is
enough for a forward matrix unit to send the vacuum into the orbit of
the commutant. The backward matrix unit need not have this property. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open Amplification
open scoped Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The algebraic orbit on the commutant side. -/
def rightOrbit (M : VonNeumannAlgebra H) (Ω : H) : Submodule ℂ H where
  carrier := {x | ∃ B ∈ M.commutant, B Ω = x}
  zero_mem' := ⟨0, zero_mem _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b, add_mem ha hb, rfl⟩
  smul_mem' := by
    rintro z _ ⟨a,ha,rfl⟩
    exact ⟨z • a, M.commutant.toStarSubalgebra.smul_mem ha _, rfl⟩

namespace Panel

variable (r : Panel H) (N : VonNeumannAlgebra H)

private theorem move_entry (i : Fin 3) (k : (r.row i).Index) (a : r.Label) :
    put i (put a ((r.row i).vector k)) ∈ rightOrbit (r.algebra N) r.vacuum := by
  let B : r.Aux →L[ℂ] r.Aux := matrixUnit a ⟨i,k⟩
  have hB : B ∈ ancilla r.Label H := matrixUnit_mem _ _
  have hm := (ampli_apart (Fin 3) (apart_ancilla r.Label N)).symm
    (diag_mem (Fin 3) hB)
  refine ⟨diag (Fin 3) B, hm, ?_⟩
  apply PiLp.ext
  intro j
  rw [diag_apply, vacuum_apply, put_apply]
  unfold B
  rw [matrixUnit_apply]
  split
  · next he => subst j; rw [embed_same]
  · next he => rw [embed_other r (Ne.symm he), map_zero]

theorem move_span {i : Fin 3} (a : r.Label) {x : H} (hx : x ∈ (r.row i).support) :
    put i (put a x) ∈ rightOrbit (r.algebra N) r.vacuum := by
  refine Submodule.span_induction (p := fun x _ =>
    put i (put a x) ∈ rightOrbit (r.algebra N) r.vacuum) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k,rfl⟩
    exact r.move_entry N i k a
  · rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ c hx

/-- The block may carry an operator from the original algebra. -/
theorem block_orbit {i j : Fin 3} {X : H →L[ℂ] H}
    (h : ∀ k, X ((r.row j).vector k) ∈ (r.row i).support) :
    r.block i j X r.vacuum ∈ rightOrbit (r.algebra N) r.vacuum := by
  rw [block_apply, vacuum_apply, embed, map_sum, map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [diag_put]
  exact r.move_span N _ (h k)

theorem unit_orbit {i j : Fin 3} (h : (r.row j).support ≤ (r.row i).support) :
    r.block i j 1 r.vacuum ∈ rightOrbit (r.algebra N) r.vacuum :=
  r.block_orbit N fun k => h ((r.row j).vector_mem k)

end Panel
end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
