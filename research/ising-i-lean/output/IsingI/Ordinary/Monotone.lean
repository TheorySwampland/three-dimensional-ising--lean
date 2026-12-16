module

public import IsingI.WireBound.Field
public import IsingI.Ordinary.Basic
import IsingI.Barrier.GKS

/-! A field restricted to an induced subgraph is dominated by the full
window field in any enclosing free lattice domain. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid

/-- The inclusion of one finite lattice domain into a larger one. -/
def gridInclusion {S T : Finset Site} (hs : S ⊆ T) : ↥S ↪ ↥T where
  toFun x := ⟨x.val, hs x.property⟩
  inj' _ _ he := Subtype.ext (congrArg (fun z : ↥T => z.val) he)

/-- Each directed bond of the smaller domain labels a bond of the larger
one with the same ordered endpoints and coupling. -/
theorem gridCoupling_le {S T : Finset Site} (hs : S ⊆ T) (u v : ↥S) :
    Harnack.coupling (graph S) u v ≤
      Harnack.coupling (graph T) (gridInclusion hs u) (gridInclusion hs v) := by
  have hb : bonds S ⊆ bonds T := by
    intro e he
    exact mem_bonds.mpr ⟨hs (mem_bonds.mp he).1, hs (mem_bonds.mp he).2⟩
  let lift : ↥(bonds S) ↪ ↥(bonds T) :=
    ⟨fun e => ⟨e.val, hb e.property⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun z : ↥(bonds T) => z.val) h)⟩
  apply Finset.sum_le_sum_of_injOn lift lift.injective.injOn (Finset.subset_univ _)
  · intro e _
    simp only [Subtype.ext_iff, Grid.left_val, Grid.right_val, Grid.coupling_eq]
    exact le_rfl
  · intro e _ _
    split_ifs <;> first | exact (graph T).nonneg e | exact le_rfl

variable {V E : Type} [DecidableEq V] [Fintype E]

theorem ordinaryCoupling_nonneg (g : RandomCurrent.Graph V E) (D : Finset V) (x y : V) :
    0 ≤ ordinaryCoupling g D x y := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> first | exact g.nonneg e | exact le_rfl

theorem ordinaryCoupling_le (g : RandomCurrent.Graph V E) (D : Finset V) :
    ordinaryCoupling g D ≤ Harnack.coupling g := by
  intro x y
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro e _ _
  split_ifs <;> first | exact g.nonneg e | exact le_rfl

theorem ordinaryField_nonneg {t : ℝ} (ht : 0 ≤ t) (W : Finset V) :
    0 ≤ ordinaryField t W :=
  fun _ => ite_nonneg ht le_rfl

/-- Fill the deleted sites, enlarge the ambient domain and restore the
entire window. All three changes increase the magnetization. -/
theorem ordinaryMean_le (n : ℕ) (D : Finset ↥(box n)) (w : ↥(box n)) (o : Site) (r : ℕ)
    (T : Finset Site) (hT : box n ⊆ T) (t : ℝ) (ht : 0 ≤ t) :
    DSS.mean (ordinaryCoupling (graph (box n)) D) (ordinaryField t (window n o r ∩ D)) w ≤
      WireBound.mag t T o r w.val := by
  rw [WireBound.mag_of_mem _ _ _ (hT w.property)]
  apply Barrier.mean_le_of_embedding (gridInclusion hT) (ordinaryCoupling_nonneg _ _)
    (Harnack.coupling_nonneg _) (ordinaryField_nonneg ht _) (WireBound.boxField_nonneg ht _ _ _)
    (fun x y => (ordinaryCoupling_le _ _ x y).trans (gridCoupling_le hT x y))
  intro i
  change (if i ∈ window n o r ∩ D then t else 0) ≤
    (if i.val ∈ translate o (box r) then t else 0)
  simp only [Finset.mem_inter, window, mem_inside]
  split_ifs <;> first | exact le_rfl | exact ht | tauto

end IsingI.BoxHit
end
