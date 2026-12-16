module

public import UniqueCFT.Lattice.Contact.Chart
public import UniqueCFT.Lattice.Wiring.Connection

/-! Removing any vertices outside an intact window leaves its local
geometry unchanged. The unperturbed interaction may have parallel edges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI Harnack

variable {V E : Type} [DecidableEq V] [Fintype E]
    (g : RandomCurrent.Graph V E) (D : Finset V)
    {o : Site} {t : ℕ} {a : Site → V}

theorem couplingOn_mem {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    Wiring.couplingOn g D x y = coupling g x y := by
  unfold Wiring.couplingOn BoxHit.ordinaryCoupling coupling
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro e _ he
  by_cases h : y = g.right e
  · rw [ite_eq_left h, ite_eq_right]
    exact fun h' => he (g.mem_edges.mpr ⟨h' ▸ hx, h ▸ hy⟩)
  · exact ite_eq_right h

theorem couplingOn_le (x y : V) : Wiring.couplingOn g D x y ≤ coupling g x y := by
  unfold Wiring.couplingOn BoxHit.ordinaryCoupling coupling
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
  intro e _ _
  exact ite_nonneg (ite_nonneg (g.nonneg e) le_rfl) le_rfl

theorem Intact.induced (H : Intact (coupling g) a o t)
    (hD : ∀ i, latticeRadius (i - o) ≤ t → a i ∈ D) :
    Intact (Wiring.couplingOn g D) a o t := by
  refine ⟨H.inj, ?_, ?_⟩
  · intro i j hi hj
    exact (couplingOn_mem g D (hD i hi) (hD j hj)).trans (H.edge i j hi hj)
  · intro i hi v hv
    obtain ⟨h₁, h₂⟩ := H.local_edge i hi v hv
    exact ⟨le_antisymm ((couplingOn_le g D _ _).trans_eq h₁) (Wiring.couplingOn_nonneg _ _ _ _),
      le_antisymm ((couplingOn_le g D _ _).trans_eq h₂) (Wiring.couplingOn_nonneg _ _ _ _)⟩

end UniqueCFT.Contact
end
