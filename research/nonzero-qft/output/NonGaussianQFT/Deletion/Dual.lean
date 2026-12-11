module

public import NonGaussianQFT.Deletion.DualEstimate
public import NonGaussianQFT.Deletion.DualLocal
public import NonGaussianQFT.Grid.Domain
public import NonGaussianQFT.Grid.LimitBox

/-! The finite-region deletion inequality for the inverse covariance of the
critical lattice field. A single layer of neighbors suffices for the corrections
in every approximating box. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

open Filter

private def neighborhood (D : Finset Site) : Finset Site :=
  D ∪ D.biUnion fun x => Finset.univ.biUnion fun i : Fin 3 =>
    {x + Pi.single i 1, x - Pi.single i 1}

private theorem inside_neighborhood_right {B D : Finset Site} (e : ↥(Grid.bonds B))
    (he : (Grid.graph B).left e ∈ Grid.inside B D) :
    (Grid.graph B).right e ∈ Grid.inside B (neighborhood D) := by
  have hx : e.val.1 ∈ D := Grid.mem_inside.mp he
  apply Grid.mem_inside.mpr
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hx,
    Finset.mem_biUnion.mpr ⟨e.val.2, Finset.mem_univ _, ?_⟩⟩)
  exact Finset.mem_insert_self _ _

private theorem inside_neighborhood_left {B D : Finset Site} (e : ↥(Grid.bonds B))
    (he : (Grid.graph B).right e ∈ Grid.inside B D) :
    (Grid.graph B).left e ∈ Grid.inside B (neighborhood D) := by
  have hx : boxBondTarget e.val ∈ D := Grid.mem_inside.mp he
  apply Grid.mem_inside.mpr
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hx,
    Finset.mem_biUnion.mpr ⟨e.val.2, Finset.mem_univ _, ?_⟩⟩)
  exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (add_sub_cancel_right _ _).symm)

private def extendProfile {B : Finset Site} (w : ↥B → ℝ) : Profile :=
  Finsupp.onFinset B (fun x => if hx : x ∈ B then w ⟨x, hx⟩ else 0) (by
    intro x hx
    by_contra h
    exact hx (dite_eq_right h))

private theorem extendProfile_apply {B : Finset Site} (w : ↥B → ℝ) (x : ↥B) :
    extendProfile w x.val = w x := by
  simp [extendProfile]

private theorem extendProfile_support {B K : Finset Site} {w : ↥B → ℝ}
    (hw : ∀ x ∉ Grid.inside B K, w x = 0) : (extendProfile w).support ⊆ K := by
  intro x hx
  have hxB : x ∈ B := Finsupp.support_onFinset_subset hx
  by_contra hxK
  have he := extendProfile_apply w ⟨x, hxB⟩
  exact (Finsupp.mem_support_iff.mp hx) (he.trans (hw _ (mt Grid.mem_inside.mp hxK)))

private theorem sum_extendProfile {B : Finset Site} (w : ↥B → ℝ) :
    (∑ x ∈ B, ∑ y ∈ B, extendProfile w x * extendProfile w y * Grid.G B x y) =
      ∑ x, ∑ y, w x * w y * (Grid.graph B).corr Finset.univ x y := by
  rw [← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [extendProfile_apply, extendProfile_apply, Grid.G_of_mem x.property y.property]

private theorem sum_corrIn_inside {D B : Finset Site} (hDB : D ⊆ B) (u : Profile) :
    (∑ x : ↥B, ∑ y : ↥B, u x.val * u y.val * (Grid.graph B).corrIn (Grid.inside B D) x y) =
      ∑ x ∈ D, ∑ y ∈ D, u x * u y * Grid.G D x y := by
  rw [sum_pair_subset hDB]
  · simp only [Grid.corrIn_inside hDB, ← Finset.sum_coe_sort B]
  · intro x y ho
    rcases ho with hx | hy
    · simp [Grid.G, hx]
    · simp [Grid.G, hy]

/-- Extend a test from D to a larger graph, retaining every value on D.
The variance on the larger graph is bounded by its original variance. -/
theorem exists_grid_extension {D B : Finset Site} (hDB : D ⊆ B) (u : Profile) :
    ∃ z : Profile, z.support ⊆ B ∧ (∀ x ∈ D, z x = u x) ∧
      (∑ x ∈ B, ∑ y ∈ B, z x * z y * Grid.G B x y) ≤
        ∑ x ∈ D, ∑ y ∈ D, u x * u y * Grid.G D x y := by
  obtain ⟨w, hw, _, hvar⟩ := (Grid.graph B).exists_variance_extension
    (Finset.subset_univ (Grid.inside B D)) (fun x => u x.val)
  refine ⟨extendProfile w, Finsupp.support_onFinset_subset, ?_, ?_⟩
  · intro x hx
    exact (extendProfile_apply w ⟨x, hDB hx⟩).trans (hw _ (Grid.mem_inside.mpr hx))
  · rw [sum_extendProfile, ← sum_corrIn_inside hDB]
    exact hvar

/-- In each sufficiently large ambient box, the finite-graph correction
can be chosen inside one fixed neighborhood of the surviving sites. -/
private theorem exists_box_extension {D B : Finset Site} (hB : neighborhood D ⊆ B)
    (u v : Profile) (hv : v.support ⊆ D) :
    ∃ w : Profile, w.support ⊆ neighborhood D ∧ dot w v = dot u v ∧
      (∑ x ∈ neighborhood D, ∑ y ∈ neighborhood D, w x * w y * Grid.G B x y) ≤
        ∑ x ∈ D, ∑ y ∈ D, u x * u y * Grid.G D x y := by
  have hDK : D ⊆ neighborhood D := Finset.subset_union_left
  have hDB := hDK.trans hB
  have hs : Grid.inside B D ⊆ Grid.inside B (neighborhood D) :=
    fun _ hx => Grid.mem_inside.mpr (hDK (Grid.mem_inside.mp hx))
  obtain ⟨w, hw, hw₀, hvar⟩ := (Grid.graph B).exists_local_extension hs
    inside_neighborhood_right inside_neighborhood_left (fun x => u x.val)
  have hsup := extendProfile_support hw₀
  refine ⟨extendProfile w, hsup, ?_, ?_⟩
  · rw [dot_symm, dot_symm u, dot_eq, dot_eq]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := (extendProfile_apply w ⟨x, hDB (hv hx)⟩).trans (hw _ (Grid.mem_inside.mpr (hv hx)))
    exact congrArg (v x * ·) h
  · rw [sum_pair_subset hB, sum_extendProfile, ← sum_corrIn_inside hDB]
    · exact hvar
    · intro x y ho
      rcases ho with hx | hy
      · simp [Finsupp.notMem_support_iff.mp (mt (@hsup x) hx)]
      · simp [Finsupp.notMem_support_iff.mp (mt (@hsup y) hy)]

/-- A lattice potential vanishing outside D gives a lower bound on the
free variance in D, using the full-lattice inverse energy. -/
theorem HasEnergyBound.le_deleted_variance {ν : CriticalState} (h : HasEnergyBound ν)
    (D : Finset Site) (u v : Profile) (hv : v.support ⊆ D) :
    2 * dot u v - energy ν v ≤ ∑ x ∈ D, ∑ y ∈ D, u x * u y * Grid.G D x y := by
  apply h.le_of_local_extensions (fun n => Grid.G (box n)) (Grid.tendsto_G_box ν)
    (neighborhood D)
  filter_upwards [eventually_subset_box (neighborhood D)] with n hn
  exact exists_box_extension hn u v hv

/-- Deleting every site outside D cannot increase the variational inverse
energy tested by a potential supported in D. -/
theorem HasEnergyBound.deletion_le_energy {ν : CriticalState} (h : HasEnergyBound ν)
    (D : Finset Site) (u v : Profile) (hv : v.support ⊆ D) :
    2 * dot u v - (∑ x ∈ D, ∑ y ∈ D, u x * u y * Grid.G D x y) ≤ energy ν v :=
  sub_le_comm.mp (h.le_deleted_variance D u v hv)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
