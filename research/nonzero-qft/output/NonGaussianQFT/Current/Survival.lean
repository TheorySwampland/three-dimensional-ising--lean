module

public import NonGaussianQFT.Current.SurvivalVisit

/-!
# Avoidance and survival after deleting the marked components

If the source component misses every mark, both source labels survive
and the exterior restrictions give the same source component. Hence a
vacuum disclosure followed by a fresh sourced pair on the surviving graph
computes every marked avoidance observable.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) {D W U : Finset V} {x y : V} {n m : State E}

/-- Cutting down to the exterior does not change a surviving component. -/
theorem root_cut_of_reached (hu : occupied n ∪ occupied m ⊆ g.edges D)
    (hr : g.reached (occupied n ∪ occupied m) W = U) (hx : x ∈ D \ U) :
    g.root x n m =
      g.root x (cut (g.edges (D \ U)) n) (cut (g.edges (D \ U)) m) := by
  have hw : W ⊆ U := hr ▸ g.subset_reached (occupied n ∪ occupied m) W
  have hs := ((g.reached_eq_iff_split hw hu).mp hr).1
  rw [Finset.union_comm (g.edges U)] at hs
  simpa only [root, reached_singleton, occupied_cut, Finset.union_inter_distrib_right] using
    g.reached_inter_edges (Finset.singleton_subset_iff.mpr hx) Finset.disjoint_sdiff.symm hs

/-- Both endpoints of a sourced current lie in the same component.
Consequently they survive together. This applies even for equal labels. -/
theorem root_avoid_iff (hx : x ∈ D) (hy : y ∈ D) (hn : g.source n = pair x y)
    (hr : g.reached (occupied n ∪ occupied m) W = U) :
    Disjoint (g.root x n m) W ↔ x ∈ D \ U ∧ y ∈ D \ U := by
  have hym : y ∈ g.root x n m :=
    g.mem_cluster.mpr ((g.linked_of_source hn).mono Finset.subset_union_left)
  subst U
  constructor
  · intro hd
    have hd' := Finset.disjoint_left.mp (g.disjoint_cluster_reached_iff.mpr hd)
    exact ⟨Finset.mem_sdiff.mpr ⟨hx, hd' (g.mem_cluster_self _ _)⟩,
      Finset.mem_sdiff.mpr ⟨hy, hd' hym⟩⟩
  · exact fun h => g.notMem_reached_iff.mp (Finset.mem_sdiff.mp h.1).2

/-- The vacuum disclosure law disintegrates every observable of a
source component avoiding the marks. No source normalization is divided
out, so zero correlations and absent labels are allowed. -/
theorem sourced_avoid (hw : W ⊆ D) (x y : V) (F : Finset V → ℝ) :
    g.sourced D x y (fun K => if Disjoint K W then F K else 0) =
      ∑ U ∈ D.powerset with W ⊆ U, g.vacancy D W U * g.sourced (D \ U) x y F := by
  by_cases hxy : x ∈ D ∧ y ∈ D
  · let H (U : Finset V) (n m : State E) :=
      if x ∈ D \ U ∧ y ∈ D \ U then
        F (g.root x (cut (g.edges (D \ U)) n) (cut (g.edges (D \ U)) m)) else 0
    have hcut :
        g.two D (pair x y) 0 (fun n m => if Disjoint (g.root x n m) W then F (g.root x n m) else 0) =
        g.two D (pair x y) 0 (fun n m => H (g.reached (occupied n ∪ occupied m) W) n m) := by
      unfold two
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      by_cases hn : g.mass D (pair x y) n = 0
      · simp [hn]
      by_cases hm : g.mass D 0 m = 0
      · simp [hm]
      have hu := Finset.union_subset (g.occupied_subset_of_mass_ne_zero hn)
        (g.occupied_subset_of_mass_ne_zero hm)
      have hiff := g.root_avoid_iff (W := W) (m := m) hxy.1 hxy.2
        (g.source_eq_of_mass_ne_zero hn) rfl
      dsimp only [H]
      rw [if_congr hiff rfl rfl]
      split
      · rename_i hs
        rw [g.root_cut_of_reached hu rfl hs.1]
      · rfl
    rw [sourced, ite_eq_left hxy, hcut, g.two_reached_sum hw _ _ H, Finset.sum_div]
    refine Finset.sum_congr rfl fun U hU => ?_
    obtain ⟨hUD, hwU⟩ := Finset.mem_filter.mp hU
    by_cases hs : x ∈ D \ U ∧ y ∈ D \ U
    · simp only [H, sourced, ite_eq_left hs]
      rw [g.two_reached_factor hwU (Finset.mem_powerset.mp hUD) (supportedIn_pair hs.1 hs.2)
        (supportedIn_zero _) (fun n m => F (g.root x n m)), vacancy]
      have hz := g.Z_pos D
      have hz' := g.Z_pos (D \ U)
      field_simp
    · simp only [H, sourced, ite_eq_right hs, ite_self, two, mul_zero, Finset.sum_const_zero,
        zero_div]
  · have hout (U : Finset V) : ¬(x ∈ D \ U ∧ y ∈ D \ U) :=
      fun h => hxy ⟨Finset.sdiff_subset h.1, Finset.sdiff_subset h.2⟩
    simp only [sourced, ite_eq_right hxy, ite_eq_right (hout _), mul_zero, Finset.sum_const_zero]

/-- The surviving pair correlation is the mass of sourced components
that avoid the marked set. -/
theorem survival_eq_sourced (hw : W ⊆ D) (x y : V) :
    g.survival D W x y = g.sourced D x y (fun K => if Disjoint K W then 1 else 0) := by
  rw [g.sourced_avoid hw x y (fun _ => 1)]
  simp only [sourced_one, survival]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
