module

public import NonGaussianQFT.Current.Cluster

/-!
# Components meeting a set of marked vertices

The reached set is the least vertex set containing the marks and closed
under all occupied edges. Cutting away its complement preserves it. The
same restriction principle applies to the surviving components.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)
variable {D S T W W' : Finset V} {U U' : Finset E} {x : V} {e : E}

/-- The union of all occupied components that meet the marked set. -/
def reached (U : Finset E) (W : Finset V) : Finset V :=
  W.biUnion fun y => g.cluster U y

/-- Two vacuum currents on `S` in which every component meets a mark. -/
def markBlock (S W : Finset V) : ℝ :=
  g.two S 0 0 (fun n m => if g.reached (occupied n ∪ occupied m) W = S then 1 else 0)

theorem markBlock_nonneg (S W : Finset V) : 0 ≤ g.markBlock S W := by
  refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) ?_
  dsimp only
  split <;> norm_num

omit [DecidableEq E] in
theorem mem_reached : x ∈ g.reached U W ↔ ∃ y ∈ W, x ∈ g.cluster U y :=
  Finset.mem_biUnion

omit [DecidableEq E] in
theorem mem_reached_iff : x ∈ g.reached U W ↔ ¬Disjoint (g.cluster U x) W := by
  rw [g.mem_reached, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨y, hy, hx⟩
    exact ⟨y, g.mem_cluster.mpr (g.mem_cluster.mp hx).symm, hy⟩
  · rintro ⟨y, hy, hw⟩
    exact ⟨y, hw, g.mem_cluster.mpr (g.mem_cluster.mp hy).symm⟩

omit [DecidableEq E] in
theorem notMem_reached_iff : x ∉ g.reached U W ↔ Disjoint (g.cluster U x) W := by
  rw [g.mem_reached_iff, not_not]

omit [DecidableEq E] in
theorem subset_reached (U : Finset E) (W : Finset V) : W ⊆ g.reached U W :=
  fun y hy => g.mem_reached.mpr ⟨y, hy, g.mem_cluster_self U y⟩

omit [DecidableEq E] in
theorem disjoint_cluster_reached_iff :
    Disjoint (g.cluster U x) (g.reached U W) ↔ Disjoint (g.cluster U x) W := by
  refine ⟨fun h => h.mono_right (g.subset_reached U W), fun h => Finset.disjoint_left.mpr ?_⟩
  intro y hy
  rw [g.notMem_reached_iff, g.cluster_eq_of_mem hy]
  exact h

omit [DecidableEq E] in
theorem reached_mono (hu : U ⊆ U') (hw : W ⊆ W') :
    g.reached U W ⊆ g.reached U' W' := by
  intro v hv
  obtain ⟨y, hy, hv⟩ := g.mem_reached.mp hv
  exact g.mem_reached.mpr ⟨y, hw hy, g.cluster_mono hu hv⟩

omit [DecidableEq E] in
theorem reached_closed (W : Finset V) (he : e ∈ U) :
    g.left e ∈ g.reached U W ↔ g.right e ∈ g.reached U W := by
  simp only [mem_reached, g.cluster_closed _ he]

omit [DecidableEq E] in
theorem reached_min (hw : W ⊆ D) (hc : ∀ e ∈ U, g.left e ∈ D ↔ g.right e ∈ D) :
    g.reached U W ⊆ D := by
  intro v hv
  obtain ⟨y, hy, hv⟩ := g.mem_reached.mp hv
  exact g.cluster_min (hw hy) hc hv

omit [DecidableEq E] in
theorem reached_subset (hu : U ⊆ g.edges D) (hw : W ⊆ D) : g.reached U W ⊆ D := by
  intro v hv
  obtain ⟨y, hy, hv⟩ := g.mem_reached.mp hv
  exact g.cluster_subset hu (hw hy) hv

omit [DecidableEq E] in
theorem reached_union (U : Finset E) (W W' : Finset V) :
    g.reached U (W ∪ W') = g.reached U W ∪ g.reached U W' :=
  Finset.union_biUnion

omit [DecidableEq E] in
@[simp] theorem reached_singleton (U : Finset E) (x : V) :
    g.reached U {x} = g.cluster U x :=
  Finset.singleton_biUnion

omit [DecidableEq E] in
@[simp] theorem reached_empty (U : Finset E) : g.reached U ∅ = ∅ := by simp [reached]

/-- In a disjoint union, exploration from marks in the first piece sees
only the occupied edges of that piece. -/
theorem reached_inter_edges (hw : W ⊆ S) (hd : Disjoint S T)
    (hu : U ⊆ g.edges S ∪ g.edges T) :
    g.reached U W = g.reached (U ∩ g.edges S) W := by
  have hsub : g.reached (U ∩ g.edges S) W ⊆ S := g.reached_subset Finset.inter_subset_right hw
  refine Finset.Subset.antisymm (g.reached_min (g.subset_reached _ _) ?_)
    (g.reached_mono Finset.inter_subset_left (Finset.Subset.refl _))
  intro e he
  rcases Finset.mem_union.mp (hu he) with hs | ht
  · exact g.reached_closed W (Finset.mem_inter.mpr ⟨he, hs⟩)
  · obtain ⟨hl, hr⟩ := g.mem_edges.mp ht
    exact iff_of_false (fun h => Finset.disjoint_left.mp hd (hsub h) hl)
      (fun h => Finset.disjoint_left.mp hd (hsub h) hr)

/-- If the marked components fill exactly `S`, no occupied edge crosses
the cut between `S` and its complement. -/
theorem reached_eq_iff_split (hw : W ⊆ S) (hu : U ⊆ g.edges D) :
    g.reached U W = S ↔ U ⊆ g.edges S ∪ g.edges (D \ S) ∧
      g.reached (U ∩ g.edges S) W = S := by
  constructor
  · intro h
    have hs : U ⊆ g.edges S ∪ g.edges (D \ S) := by
      intro e he
      have hclosed : g.left e ∈ S ↔ g.right e ∈ S := by
        rw [← h]
        exact g.reached_closed W he
      by_cases hl : g.left e ∈ S
      · exact Finset.mem_union_left _ (g.mem_edges.mpr ⟨hl, hclosed.mp hl⟩)
      · obtain ⟨hlD, hrD⟩ := g.mem_edges.mp (hu he)
        exact Finset.mem_union_right _ (g.mem_edges.mpr ⟨Finset.mem_sdiff.mpr ⟨hlD, hl⟩,
          Finset.mem_sdiff.mpr ⟨hrD, mt hclosed.mpr hl⟩⟩)
    exact ⟨hs, (g.reached_inter_edges hw Finset.disjoint_sdiff hs).symm.trans h⟩
  · rintro ⟨hs, h⟩
    exact (g.reached_inter_edges hw Finset.disjoint_sdiff hs).trans h

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
