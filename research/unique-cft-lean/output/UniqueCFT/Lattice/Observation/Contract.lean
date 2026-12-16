module

public import UniqueCFT.Lattice.Observation.ArrayEstimate
public import UniqueCFT.Lattice.ExternalField.ContractIntact

/-!
Local observation windows survive a remote contraction. Although the
terminal is obtained by contraction, the interior chart always uses the
injective map `some`, so its geometry is the original lattice geometry.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack Mixing Overlap
open scoped RealInnerProductSpace

variable {V L : Type} [DecidableEq V] [Fintype L] {G : RandomCurrent.Graph V L}
    {D : Finset Site} {o : ↥D} {r : ℕ} {e : ↥D ↪ V} {T : Finset V}

/-- Contraction of vertices disjoint from the local domain leaves the
couplings inside it unchanged, including the no-exit condition. -/
theorem Overlap.WindowEmbedding.contract (h : WindowEmbedding (coupling G) e o r)
    (hT : ∀ i, e i ∉ T) :
    WindowEmbedding (coupling (contractGraph G T)) (e.trans Function.Embedding.some) o r := by
  have hc (i) : contractVertex T (e i) = some (e i) := ite_eq_right (hT i)
  refine ⟨coupling_nonneg _, ?_, ?_⟩
  · intro i j
    change coupling (contractGraph G T) (some (e i)) (some (e j)) = _
    rw [← hc i, ← hc j, coupling_contract G (hT i) (hT j), h.induced]
  intro i hi u hu
  have hzero (j : V) (hj : contractVertex T j = u) :
      coupling G j (e i) = 0 ∧ coupling G (e i) j = 0 := by
    have hout : j ∉ Set.range e := by
      rintro ⟨k, rfl⟩
      exact hu ⟨k, (hc k).symm.trans hj⟩
    exact (add_eq_zero_iff_of_nonneg (coupling_nonneg G _ _) (coupling_nonneg G _ _)).mp
      (h.cut i hi j hout)
  change coupling (contractGraph G T) u (some (e i)) +
    coupling (contractGraph G T) (some (e i)) u = 0
  rw [← hc i]
  refine (add_eq_zero_iff_of_nonneg (coupling_nonneg _ _ _)
    (coupling_nonneg _ _ _)).mpr ⟨?_, ?_⟩
  · apply coupling_contract_zero
    intro j k hj hk
    rw [← (contractVertex_eq_iff (hT i) k).mp hk.symm]
    exact (hzero j hj).1
  · apply coupling_contract_zero
    intro j k hj hk
    rw [← (contractVertex_eq_iff (hT i) j).mp hj.symm]
    exact (hzero k hk).2

namespace Observation.Gibbs

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {S U : Finset ↥D} {H : B → ↥D → ℝ} {v : ↥D → B} {s : ℝ}

/-- No global field formula is required. Within a local window the
exterior data enter only through the corresponding orthogonal coordinate. -/
theorem arrayGeometry_contract
    (hsep : ∀ i ∈ S, ∀ j ∈ U, ⌊s⌋₊ < latticeRadius (j.val - i.val))
    (hH : ∀ i ∈ S, ∀ j : ↥D, latticeRadius (j.val - i.val) < ⌊s⌋₊ →
      ∀ b, H b j = ⟪v j, b⟫) :
    ArrayGeometry S (coupling (contractGraph (Grid.graph D) U))
      (fun b => contractField U (H b)) none Function.Embedding.some v s := by
  have hfar (i : ↥S) (j : ↥(localBox i.val s)) : localInclusion i.val s j ∉ U := by
    intro hj
    exact (hsep _ i.property _ hj).not_ge (Finset.mem_filter.mp j.property).2
  refine ⟨fun i => (localBox_embedding i.val s).contract (hfar i),
    fun _ _ _ => Option.some_ne_none _, ?_⟩
  intro i j hj b
  change contractField U (H b) (some (localInclusion i.val s j)) = _
  rw [contractField_some, ite_eq_right (hfar i j)]
  exact hH i.val i.property _ hj b

end Observation.Gibbs
end UniqueCFT
end
