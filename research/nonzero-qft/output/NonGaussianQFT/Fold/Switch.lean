module

public import NonGaussianQFT.Fold.Basic
public import NonGaussianQFT.Current.MarkBasic
public import NonGaussianQFT.Current.Switch
import NonGaussianQFT.Current.PairingVisit

/-! Switching between two half-graph currents sharing a plane of matched sources. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- A constant observable gives the seam partition function. -/
theorem fold_const_one (P D : Finset V) (p q : Source V) :
    g.fold P D p q (fun _ _ => 1) = g.seam P D D p q := by
  simp only [fold, seam, two_const_one]

omit [DecidableEq E] in
/-- If the source is a single label plus plane terms, its component must meet
the plane. Otherwise the sum of the source over that component would be odd. -/
theorem mem_reached_of_source_vertex_add {P : Finset V} {t : Source V} {y : V}
    {m : State E} {U : Finset E} (ht : t ∈ planeIndices P)
    (hm : g.source m = Current.vertex y + t) (hu : occupied m ⊆ U) :
    y ∈ g.reached U P := by
  by_contra hy
  have hd := g.notMem_reached_iff.mp hy
  have hs : (∑ v ∈ g.cluster U y, g.source m v) = 0 :=
    g.sum_source_eq_zero fun _ he => g.cluster_closed y (hu he)
  have ht0 : (∑ v ∈ g.cluster U y, t v) = 0 :=
    Finset.sum_eq_zero fun _ hv => mem_planeIndices.mp ht _ (Finset.disjoint_left.mp hd hv)
  rw [hm] at hs
  simp only [Pi.add_apply, Finset.sum_add_distrib, Current.vertex, Pi.single_apply,
    Finset.sum_ite_eq', g.mem_cluster_self, ite_true, ht0, add_zero, one_ne_zero] at hs

/-- Resolve the occupied union before choosing a switching path. -/
private theorem fold_partition_union (P D : Finset V) (p q : Source V) (y : V)
    (F : Finset E → ℝ) :
    g.fold P D p q (fun n m =>
      if y ∈ g.reached (occupied n ∪ occupied m) P then F (occupied n ∪ occupied m) else 0) =
    ∑ U : Finset E with y ∈ g.reached U P,
      g.fold P D p q (fun n m => if occupied n ∪ occupied m = U then F U else 0) := by
  unfold fold
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  unfold two
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

/-- At a fixed occupied union, choose a plane label in the component of `y`.
Switching along the link changes both source sets by the two labels. The plane
label is absorbed by translating the index of the seam sum. -/
private theorem fold_switch_at_union {P : Finset V} (D : Finset V) (p q : Source V)
    {y : V} {U : Finset E} (hy : y ∈ g.reached U P) (a : ℝ) :
    g.fold P D p q (fun n m => if occupied n ∪ occupied m = U then a else 0) =
    g.fold P D (p + Current.vertex y) (q + Current.vertex y)
      (fun n m => if occupied n ∪ occupied m = U then a else 0) := by
  obtain ⟨z, hz, hzy⟩ := g.mem_reached.mp hy
  obtain ⟨c, hc, hb⟩ := (g.mem_cluster.mp hzy).symm
  have hz' : SupportedIn (Current.vertex z) P := by
    intro v hv
    have hne : v ≠ z := fun he => hv (he ▸ hz)
    simp [Current.vertex, Pi.single_eq_of_ne hne]
  have htz (t : Source V) (ht : t ∈ planeIndices P) :
      t + Current.vertex z ∈ planeIndices P :=
    mem_planeIndices.mpr ((mem_planeIndices.mp ht).add hz')
  have hcancel (t : Source V) : t + Current.vertex z + Current.vertex z = t := by
    rw [add_assoc, show Current.vertex z + Current.vertex z = 0 from pair_self z, add_zero]
  unfold fold
  refine Finset.sum_bij (fun t _ => t + Current.vertex z) htz
    (fun _ _ _ _ he => add_right_cancel he) (fun t ht => ⟨_, htz t ht, hcancel t⟩) ?_
  intro t _
  have hshift (s : Source V) :
      s + Current.vertex y + (t + Current.vertex z) = s + t + Current.boundary g.left g.right c := by
    rw [hb, pair]
    ac_rfl
  rw [hshift p, hshift q]
  apply g.two_switch_fixed D _ _ ∅ c
  · intro n m n' m' he _ _
    rw [he]
  · simp
  · intro n m hnm e he
    have hu : occupied n ∪ occupied m = U := by
      by_contra h
      exact hnm (ite_eq_right h)
    exact hc e (hu ▸ he)

/-- An arbitrary pair of source sets may be toggled simultaneously at a label
on the event that the label is connected to the plane. -/
theorem fold_switch_reached (P D : Finset V) (p q : Source V) (y : V) (F : Finset E → ℝ) :
    g.fold P D p q (fun n m =>
      if y ∈ g.reached (occupied n ∪ occupied m) P then F (occupied n ∪ occupied m) else 0) =
    g.fold P D (p + Current.vertex y) (q + Current.vertex y) (fun n m =>
      if y ∈ g.reached (occupied n ∪ occupied m) P then F (occupied n ∪ occupied m) else 0) := by
  rw [g.fold_partition_union, g.fold_partition_union]
  exact Finset.sum_congr rfl fun U hU =>
    g.fold_switch_at_union D p q (Finset.mem_filter.mp hU).2 (F U)

/-- With a vacuum second source the reverse connection is automatic. -/
theorem fold_switch (P D : Finset V) (p : Source V) (y : V) (F : Finset E → ℝ) :
    g.fold P D p 0 (fun n m =>
      if y ∈ g.reached (occupied n ∪ occupied m) P then F (occupied n ∪ occupied m) else 0) =
    g.fold P D (p + Current.vertex y) (Current.vertex y)
      (fun n m => F (occupied n ∪ occupied m)) := by
  rw [g.fold_switch_reached, zero_add]
  unfold fold two
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : g.mass D (Current.vertex y + t) m = 0
  · simp [hm]
  · have hy : y ∈ g.reached (occupied n ∪ occupied m) P :=
      g.mem_reached_of_source_vertex_add ht (g.source_eq_of_mass_ne_zero hm)
        Finset.subset_union_right
    simp only [hy, ite_true]

/-- Transfer one of a pair of labels to the other half, retaining any
observable of the occupied union, for instance an avoidance indicator. -/
theorem fold_pair_reached (P D : Finset V) (x y : V) (F : Finset E → ℝ) :
    g.fold P D (pair x y) 0 (fun n m =>
      if y ∈ g.reached (occupied n ∪ occupied m) P then F (occupied n ∪ occupied m) else 0) =
    g.fold P D (Current.vertex x) (Current.vertex y) (fun n m => F (occupied n ∪ occupied m)) := by
  have h : pair x y + Current.vertex y = Current.vertex x := by
    rw [pair, add_assoc, show Current.vertex y + Current.vertex y = 0 from pair_self y, add_zero]
  rw [g.fold_switch, h]

/-- Mass of the event that the second label of a pair reaches the plane. -/
theorem fold_pair_reached_eq_seam (P D : Finset V) (x y : V) :
    g.fold P D (pair x y) 0 (fun n m =>
      if y ∈ g.reached (occupied n ∪ occupied m) P then 1 else 0) =
    g.seam P D D (Current.vertex x) (Current.vertex y) :=
  (g.fold_pair_reached P D x y (fun _ => 1)).trans (g.fold_const_one _ _ _ _)

/-- In the vacuum experiment a visit to the plane inserts one copy of the
observed label into each half. -/
theorem fold_zero_reached (P D : Finset V) (x : V) (F : Finset E → ℝ) :
    g.fold P D 0 0 (fun n m =>
      if x ∈ g.reached (occupied n ∪ occupied m) P then F (occupied n ∪ occupied m) else 0) =
    g.fold P D (Current.vertex x) (Current.vertex x) (fun n m => F (occupied n ∪ occupied m)) := by
  rw [g.fold_switch, zero_add]

/-- Unweighted mass of a connection from one site to the plane in the vacuum. -/
theorem fold_zero_reached_eq_seam (P D : Finset V) (x : V) :
    g.fold P D 0 0 (fun n m =>
      if x ∈ g.reached (occupied n ∪ occupied m) P then 1 else 0) =
    g.seam P D D (Current.vertex x) (Current.vertex x) :=
  (g.fold_zero_reached P D x (fun _ => 1)).trans (g.fold_const_one _ _ _ _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
