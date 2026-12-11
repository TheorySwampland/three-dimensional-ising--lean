module

public import NonGaussianQFT.Current.Basic

/-! Connectivity and the parity of current sources in closed vertex sets. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [DecidableEq V]

@[simp] theorem pair_self (x : V) : pair x x = 0 := by
  funext v
  exact CharTwo.add_self_eq_zero _

theorem pair_comm (x y : V) : pair x y = pair y x := add_comm _ _

theorem pair_add (x y z : V) : pair x y + pair y z = pair x z := by
  unfold pair
  rw [add_assoc, ← add_assoc (Current.vertex y)]
  rw [show Current.vertex y + Current.vertex y = 0 from pair_self y, zero_add]

@[simp] theorem pair_add_self (x y : V) : pair x y + pair x y = 0 := by
  funext v
  exact CharTwo.add_self_eq_zero (pair x y v)

namespace Graph

variable [Fintype E] {U W : Finset E} {x y z : V}

@[simp] theorem Linked.refl (g : Graph V E) (U : Finset E) (x : V) : g.Linked U x x := by
  refine ⟨0, fun _ _ => rfl, ?_⟩
  rw [pair_self]
  funext v
  simp [Current.boundary]

theorem Linked.symm {g : Graph V E} (h : g.Linked U x y) : g.Linked U y x := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, hc, he.trans (pair_comm x y)⟩

theorem Linked.trans {g : Graph V E} (h : g.Linked U x y) (h' : g.Linked U y z) :
    g.Linked U x z := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨d, hd, he'⟩ := h'
  refine ⟨c + d, fun e hne => by simp [hc e hne, hd e hne], ?_⟩
  rw [Current.boundary_add, he, he', pair_add]

theorem Linked.mono {g : Graph V E} (h : g.Linked U x y) (hu : U ⊆ W) : g.Linked W x y := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, fun e hne => hc e (fun he => hne (hu he)), he⟩

variable (g : Graph V E)

theorem linked_edge {e : E} (he : e ∈ U) : g.Linked U (g.left e) (g.right e) := by
  classical
  refine ⟨Pi.single e 1, ?_, ?_⟩
  · intro d hd
    have hne : d ≠ e := fun h => hd (h ▸ he)
    simp [Pi.single_eq_of_ne hne]
  · funext v
    unfold Current.boundary
    rw [Finset.sum_eq_single e]
    · simp [pair]
    · intro d _ hd
      simp [Pi.single_eq_of_ne hd]
    · simp

private theorem parity_zero_of_notMem {n : State E} {e : E} (h : e ∉ occupied n) :
    parity n e = 0 := by
  have hn : n e = 0 := by simpa using h
  simp [parity, hn]

/-- A current links its two sources using the edges of odd multiplicity. -/
theorem linked_of_source {n : State E} (h : g.source n = pair x y) :
    g.Linked (occupied n) x y :=
  ⟨parity n, fun _ he => parity_zero_of_notMem he, h⟩

/-- The same conclusion holds for a sum of currents with two total sources. -/
theorem linked_of_source_add [DecidableEq E] {n m : State E}
    (h : g.source n + g.source m = pair x y) : g.Linked (occupied n ∪ occupied m) x y := by
  refine ⟨parity n + parity m, ?_, ?_⟩
  · intro e he
    obtain ⟨hn, hm⟩ := not_or.mp (mt Finset.mem_union.mpr he)
    rw [Pi.add_apply, parity_zero_of_notMem hn, parity_zero_of_notMem hm, add_zero]
  · rw [Current.boundary_add]
    exact h

private theorem sum_vertex (D : Finset V) (v : V) :
    (∑ w ∈ D, Current.vertex v w) = if v ∈ D then 1 else 0 := by
  simp_rw [Current.vertex, Pi.single_apply]
  exact Finset.sum_ite_eq' D v fun _ => 1

/-- Each edge of a closed vertex set contributes either zero or two endpoints. -/
theorem sum_boundary_eq_zero {D : Finset V} {c : E → ZMod 2}
    (hc : ∀ e ∉ U, c e = 0) (hD : ∀ e ∈ U, g.left e ∈ D ↔ g.right e ∈ D) :
    (∑ v ∈ D, Current.boundary g.left g.right c v) = 0 := by
  unfold Current.boundary
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.mul_sum]
  by_cases he : e ∈ U
  · simp only [Finset.sum_add_distrib, sum_vertex, hD e he, CharTwo.add_self_eq_zero, mul_zero]
  · rw [hc e he, zero_mul]

/-- The total source in a set closed under occupied edges vanishes modulo two. -/
theorem sum_source_eq_zero {D : Finset V} {n : State E}
    (hD : ∀ e ∈ occupied n, g.left e ∈ D ↔ g.right e ∈ D) :
    (∑ v ∈ D, g.source n v) = 0 :=
  g.sum_boundary_eq_zero (fun _ he => parity_zero_of_notMem he) hD

variable [Fintype V]

@[simp] theorem mem_cluster_self (U : Finset E) (x : V) : x ∈ g.cluster U x :=
  g.mem_cluster.mpr (Linked.refl g U x)

theorem cluster_mono (hu : U ⊆ W) : g.cluster U x ⊆ g.cluster W x :=
  fun _ hy => g.mem_cluster.mpr ((g.mem_cluster.mp hy).mono hu)

theorem cluster_closed (x : V) {e : E} (he : e ∈ U) :
    g.left e ∈ g.cluster U x ↔ g.right e ∈ g.cluster U x := by
  rw [g.mem_cluster, g.mem_cluster]
  exact ⟨fun h => h.trans (g.linked_edge he), fun h => h.trans (g.linked_edge he).symm⟩

theorem cluster_eq_of_mem (hy : y ∈ g.cluster U x) : g.cluster U y = g.cluster U x := by
  have hxy := g.mem_cluster.mp hy
  ext z
  rw [g.mem_cluster, g.mem_cluster]
  exact ⟨hxy.trans, hxy.symm.trans⟩

/-- Any closed set containing the root must contain the other endpoint of
every link from the root, by summing the boundary of the link over the set. -/
theorem cluster_min {D : Finset V} (hx : x ∈ D) (hc : ∀ e ∈ U, g.left e ∈ D ↔ g.right e ∈ D) :
    g.cluster U x ⊆ D := by
  intro y hy
  obtain ⟨c, hu, hpair⟩ := g.mem_cluster.mp hy
  have hsum := g.sum_boundary_eq_zero hu hc
  rw [hpair] at hsum
  by_contra h
  simp [pair, Finset.sum_add_distrib, sum_vertex, hx, h] at hsum

theorem cluster_subset {D : Finset V} (hu : U ⊆ g.edges D) (hx : x ∈ D) : g.cluster U x ⊆ D := by
  apply g.cluster_min hx
  intro e he
  obtain ⟨hl, hr⟩ := (g.mem_edges).mp (hu he)
  exact iff_of_true hl hr

/-- Links persist if each old edge can be replaced by a link in the new graph. -/
theorem Linked.congr {g : Graph V E} (h : g.Linked U x y)
    (he : ∀ e ∈ U, g.Linked W (g.left e) (g.right e)) : g.Linked W x y := by
  apply g.mem_cluster.mp
  refine g.cluster_min (g.mem_cluster_self W x) ?_ (g.mem_cluster.mpr h)
  intro e hu
  rw [g.mem_cluster, g.mem_cluster]
  exact ⟨fun h' => h'.trans (he e hu), fun h' => h'.trans (he e hu).symm⟩

/-- A label among four total sources has at least one of the other three labels
in its component. This also covers coincident source sites. -/
theorem linked_partner [DecidableEq E] {n m : State E} {a b c d : V}
    (h : g.source n + g.source m = pair a b + pair c d) :
    g.Linked (occupied n ∪ occupied m) a b ∨ g.Linked (occupied n ∪ occupied m) a c ∨
      g.Linked (occupied n ∪ occupied m) a d := by
  let C := g.cluster (occupied n ∪ occupied m) a
  have hn : (∑ v ∈ C, g.source n v) = 0 :=
    g.sum_source_eq_zero fun _ he => g.cluster_closed a (Finset.mem_union_left _ he)
  have hm : (∑ v ∈ C, g.source m v) = 0 :=
    g.sum_source_eq_zero fun _ he => g.cluster_closed a (Finset.mem_union_right _ he)
  have hs : (∑ v ∈ C, (g.source n + g.source m) v) = 0 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hn, hm, add_zero]
  rw [h] at hs
  by_contra! hnone
  obtain ⟨hb, hc, hd⟩ := hnone
  simp [C, pair, Finset.sum_add_distrib, sum_vertex, hb, hc, hd] at hs

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
