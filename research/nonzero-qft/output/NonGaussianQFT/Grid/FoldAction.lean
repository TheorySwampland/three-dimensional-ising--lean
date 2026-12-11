module

public import NonGaussianQFT.Grid.FoldGeometry
public import NonGaussianQFT.Fold.GlueAction

/-! The symmetric box action splits into two copies of the same half-box
action. Edges in the common plane receive half their original coupling in
each copy. There is no interaction between the two strict interiors. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.BoxFold

open RandomCurrent

/-- Retain all labels while halving the couplings on the separating plane. -/
def half (r : ℕ) (i : Fin 3) : Graph ↥(box r) ↥(bonds (box r)) where
  left := (graph (box r)).left
  right := (graph (box r)).right
  coupling e := if e ∈ (graph (box r)).edges (plane r i) then criticalBeta / 2 else criticalBeta
  nonneg e := by
    split
    · exact div_nonneg criticalBeta_nonneg (by norm_num)
    · exact criticalBeta_nonneg

variable {r : ℕ} {i : Fin 3}

theorem half_edges (D : Finset ↥(box r)) :
    (half r i).edges D = (graph (box r)).edges D := rfl

theorem half_left (e : ↥(bonds (box r))) :
    (half r i).left e = (graph (box r)).left e := rfl

theorem half_right (e : ↥(bonds (box r))) :
    (half r i).right e = (graph (box r)).right e := rfl

theorem half_coupling (e : ↥(bonds (box r))) :
    (half r i).coupling e =
      if e ∈ (graph (box r)).edges (plane r i) then criticalBeta / 2 else criticalBeta := rfl

/-- The half-box interaction agrees with the original interaction away from
the plane, on every induced domain in the open half-box. -/
theorem inner (S : Finset ↥(box r)) (hS : S ⊆ side r i) (σ : BoxConfig r) :
    (half r i).action S σ = (graph (box r)).action S σ := by
  unfold Graph.action
  rw [half_edges]
  apply Finset.sum_congr rfl
  intro e he
  have hn := Finset.disjoint_left.mp
    ((graph (box r)).edges_disjoint ((disjoint r i).mono_left hS)) he
  rw [half_left, half_right, half_coupling, ite_eq_right hn, coupling_eq]

private theorem flipEdge_coupling (e : ↥(bonds (box r))) :
    (half r i).coupling (flipEdge r i e) = (half r i).coupling e := by
  simp only [half_coupling, Graph.mem_edges, mem_plane]
  rcases flipEdge_ends (i := i) e with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
    simp only [hl, hr, flip_height, neg_eq_zero, and_comm]

/-- Reindex the negative half by positive labels, reversing normal bonds. -/
theorem action_reflect (T : Finset ↥(box r)) (σ : BoxConfig r) :
    (half r i).action (T.map (flip r i).toEmbedding ∪ plane r i) σ =
      (half r i).action (T ∪ plane r i) (σ ∘ flip r i) := by
  unfold Graph.action
  symm
  apply Finset.sum_equiv (flipEdge r i)
  · intro e
    simp only [half_edges, Graph.mem_edges, Finset.mem_union, mem_flip_map, mem_plane]
    rcases flipEdge_ends (i := i) e with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      simp only [hl, hr, invol, flip_height, neg_eq_zero, and_comm]
  · intro e _
    simp only [flipEdge_coupling, half_left, half_right, Function.comp_apply]
    rcases flipEdge_ends (i := i) e with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      simp only [hl, hr, mul_comm]

private theorem action_add_plane (D : Finset ↥(box r)) (hD : plane r i ⊆ D) (σ : BoxConfig r) :
    (graph (box r)).action D σ =
      (half r i).action D σ + (half r i).action (plane r i) σ := by
  have h (e : ↥(bonds (box r))) :
      (graph (box r)).coupling e = (half r i).coupling e +
        if e ∈ (graph (box r)).edges (plane r i) then (half r i).coupling e else 0 := by
    rw [coupling_eq, half_coupling]
    split <;> simp
  simp only [Graph.action, half_edges, half_left, half_right, h, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr ((graph (box r)).edges_mono hD)]

/-- Every edge of a union of closed half-domains belongs wholly to one side. -/
private theorem edges_union (S T : Finset ↥(box r)) (hS : S ⊆ side r i)
    (hT : ∀ x ∈ T, x.val i < 0) :
    let g := graph (box r)
    g.edges ((S ∪ plane r i) ∪ (T ∪ plane r i)) =
      g.edges (S ∪ plane r i) ∪ g.edges (T ∪ plane r i) := by
  let g := graph (box r)
  let D := (S ∪ plane r i) ∪ (T ∪ plane r i)
  have hpos (x : ↥(box r)) (hx : x ∈ D) (h : 0 ≤ x.val i) : x ∈ S ∪ plane r i := by
    rcases Finset.mem_union.mp hx with hs | ht
    · exact hs
    · rcases Finset.mem_union.mp ht with ht | hp
      · exact (h.not_gt (hT x ht)).elim
      · exact Finset.mem_union_right _ hp
  have hneg (x : ↥(box r)) (hx : x ∈ D) (h : x.val i ≤ 0) : x ∈ T ∪ plane r i := by
    rcases Finset.mem_union.mp hx with hs | ht
    · rcases Finset.mem_union.mp hs with hs | hp
      · exact (h.not_gt (mem_side.mp (hS hs))).elim
      · exact Finset.mem_union_right _ hp
    · exact ht
  refine Finset.Subset.antisymm ?_ (Finset.union_subset (g.edges_mono Finset.subset_union_left)
    (g.edges_mono Finset.subset_union_right))
  intro e he
  obtain ⟨hl, hr⟩ := g.mem_edges.mp he
  rcases (coordinateMirror i).edge e.val.1 e.val.2 with h | h
  · exact Finset.mem_union_left _ (g.mem_edges.mpr ⟨hpos _ hl h.1, hpos _ hr h.2⟩)
  · exact Finset.mem_union_right _ (g.mem_edges.mpr ⟨hneg _ hl h.1, hneg _ hr h.2⟩)

private theorem action_union (S T : Finset ↥(box r)) (hS : S ⊆ side r i)
    (hT : ∀ x ∈ T, x.val i < 0) (σ : BoxConfig r) :
    (graph (box r)).action ((S ∪ plane r i) ∪ (T ∪ plane r i)) σ =
      (half r i).action (S ∪ plane r i) σ + (half r i).action (T ∪ plane r i) σ := by
  have hd : Disjoint S T :=
    Finset.disjoint_left.mpr fun x hs ht => (mem_side.mp (hS hs)).asymm (hT x ht)
  have hi : (graph (box r)).edges (S ∪ plane r i) ∩ (graph (box r)).edges (T ∪ plane r i) =
      (graph (box r)).edges (plane r i) := by
    have hi' : (S ∪ plane r i) ∩ (T ∪ plane r i) = plane r i := by
      rw [← Finset.inter_union_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd,
        Finset.empty_union]
    let g := graph (box r)
    refine Eq.trans ?_ (congrArg g.edges hi')
    ext e
    simp only [Finset.mem_inter, Graph.mem_edges]
    tauto
  rw [action_add_plane _ (Finset.subset_union_right.trans Finset.subset_union_left)]
  simp only [Graph.action, half_edges]
  rw [edges_union S T hS hT, ← hi]
  exact Finset.sum_union_inter

/-- The full action is a sum over the two closed half-domains, with the
spins of the second domain pulled back by the coordinate reflection. -/
theorem join (S : Finset ↥(box r)) (hS : S ⊆ side r i)
    (T : Finset ↥(box r)) (hT : T ⊆ side r i) (σ : BoxConfig r) :
    (graph (box r)).action (S ∪ plane r i ∪ T.map (flip r i).toEmbedding) σ =
      (half r i).action (S ∪ plane r i) σ +
      (half r i).action (T ∪ plane r i) (σ ∘ flip r i) := by
  let U := T.map (flip r i).toEmbedding
  have hn (x : ↥(box r)) (hx : x ∈ U) : x.val i < 0 := by
    simpa using mem_side.mp (hT (mem_flip_map.mp hx))
  have hu : S ∪ plane r i ∪ U = (S ∪ plane r i) ∪ (U ∪ plane r i) := by
    ext x
    simp only [Finset.mem_union]
    tauto
  rw [← action_reflect, hu]
  exact action_union S U hS hn σ

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.BoxFold
end
