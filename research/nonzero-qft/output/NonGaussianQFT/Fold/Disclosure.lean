module

public import NonGaussianQFT.Fold.Domain
public import NonGaussianQFT.Current.MarkCongr

/-! Disclosing the positive-side components of the marked vertices.
The same internal block occurs in the ordinary and reflected experiments. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

namespace FoldedGraph

variable (M : FoldedGraph V E)

variable {W U : Finset V} {x : V}

omit [DecidableEq E] in
private theorem reached_disjoint_comm (g : Graph V E) (B : Finset E) (P W : Finset V) :
    Disjoint (g.reached B P) W ↔ Disjoint (g.reached B W) P := by
  simp only [Finset.disjoint_left, g.mem_reached, g.mem_cluster]
  constructor
  · rintro h z ⟨w, hw, hwz⟩ hz
    exact h ⟨z, hz, hwz.symm⟩ hw
  · rintro h w ⟨z, hz, hzw⟩ hw
    exact h ⟨w, hw, hzw.symm⟩ hz

private theorem front_partition (W : Finset V) :
    (M.front.powerset.filter fun U => W ⊆ U).filter (fun U => Disjoint U M.plane) =
      M.side.powerset.filter (fun U => W ⊆ U) := by
  ext U
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨⟨hU, hw⟩, hd⟩ => ⟨?_, hw⟩, fun ⟨hs, hw⟩ =>
    ⟨⟨hs.trans Finset.subset_union_left, hw⟩, Disjoint.mono_left hs M.disjoint⟩⟩
  exact fun y hy => (Finset.mem_union.mp (hU hy)).resolve_right (Finset.disjoint_left.mp hd hy)

/-- A single inserted vertex in each color is connected to the plane.
Consequently it cannot occur in the disclosed set on avoidance. -/
private theorem reached_plane_sector {p t : Source V} (ht : t ∈ planeIndices M.plane)
    (hw : W ⊆ U) (hu : U ⊆ M.side)
    (hp : p = 0 ∨ ∃ y ∈ M.side, p = Current.vertex y) :
    M.half.two M.front (p + t) (p + t) (fun n m =>
      if M.half.reached (occupied n ∪ occupied m) W = U then 1 else 0) =
      M.full.markBlock U W * (M.half.Z (M.front \ U) (p + t)) ^ 2 := by
  have hr : M.half.markBlock U W = M.full.markBlock U W :=
    M.half.markBlock_eq_of_Z M.full hw fun T hT => M.inner T (hT.trans hu) 0
  by_cases hs : SupportedIn (p + t) (M.front \ U)
  · rw [M.half.two_reached_factor_const hw (show U ⊆ M.front from hu.trans Finset.subset_union_left) hs hs,
      hr, sq, mul_assoc]
  have hz : M.half.Z (M.front \ U) (p + t) = 0 :=
    Finset.sum_eq_zero fun _ _ => by
      by_contra hn
      exact hs (M.half.supportedIn_of_mass_ne_zero hn)
  rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have ht' : SupportedIn t (M.front \ U) := by
    rw [M.front_sdiff hu]
    exact (mem_planeIndices.mp ht).mono Finset.subset_union_right
  rcases hp with rfl | ⟨y, hy, rfl⟩
  · exact False.elim (hs (by simpa using ht'))
  have hyU : y ∈ U := by
    by_contra h
    exact hs ((vertex_supported (Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ hy, h⟩)).add ht')
  unfold Graph.two
  refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun m _ => ?_
  by_cases hn : M.half.mass M.front (Current.vertex y + t) n = 0
  · simp [hn]
  have hyP : y ∈ M.half.reached (occupied n ∪ occupied m) M.plane :=
    M.half.mem_reached_of_source_vertex_add ht (M.half.source_eq_of_mass_ne_zero hn)
      Finset.subset_union_left
  have he : M.half.reached (occupied n ∪ occupied m) W ≠ U := by
    intro h
    obtain ⟨z, hz, hzy⟩ := M.half.mem_reached.mp hyP
    have heq := M.half.cluster_eq_of_mem hzy
    have hsub := M.half.cluster_min (U := occupied n ∪ occupied m) (h.symm ▸ hyU : y ∈ M.half.reached (occupied n ∪ occupied m) W)
      (fun _ he => M.half.reached_closed W he)
    have hzU := hsub (show z ∈ M.half.cluster (occupied n ∪ occupied m) y by
      rw [heq]; exact M.half.mem_cluster_self _ _)
    exact Finset.disjoint_left.mp M.disjoint (hu (h ▸ hzU)) hz
  simp [he]

private theorem two_avoid_sector {p t : Source V} (ht : t ∈ planeIndices M.plane)
    (hw : W ⊆ M.side) (hp : p = 0 ∨ ∃ y ∈ M.side, p = Current.vertex y) :
    M.half.two M.front (p + t) (p + t) (fun n m =>
      if Disjoint (M.half.reached (occupied n ∪ occupied m) M.plane) W then 1 else 0) =
      ∑ U ∈ M.side.powerset with W ⊆ U,
        M.full.markBlock U W * M.half.Z (M.front \ U) (p + t) ^ 2 := by
  simp_rw [reached_disjoint_comm M.half _ M.plane W]
  rw [M.half.two_reached_sum (show W ⊆ M.front from hw.trans Finset.subset_union_left) (p+t) (p+t)
    (fun U _ _ => if Disjoint U M.plane then 1 else 0), ← M.front_partition W]
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun U hU => ?_
  obtain ⟨hU, hw⟩ := Finset.mem_filter.mp hU
  by_cases hd : Disjoint U M.plane
  · have hu : U ⊆ M.side := fun y hy =>
      (Finset.mem_union.mp (Finset.mem_powerset.mp hU hy)).resolve_right
        (Finset.disjoint_left.mp hd hy)
    simp only [hd, ite_true]
    exact M.reached_plane_sector ht hw hu hp
  · simp [hd, Graph.two]

private theorem fold_avoid_sector {p : Source V} (hw : W ⊆ M.side)
    (hp : p = 0 ∨ ∃ y ∈ M.side, p = Current.vertex y) :
    M.half.fold M.plane M.front p p (fun n m =>
      if Disjoint (M.half.reached (occupied n ∪ occupied m) M.plane) W then 1 else 0) =
      ∑ U ∈ M.side.powerset with W ⊆ U, M.full.markBlock U W *
        M.half.seam M.plane (M.front \ U) (M.front \ U) p p := by
  unfold Graph.fold
  refine Eq.trans (Finset.sum_congr rfl fun _ ht => M.two_avoid_sector ht hw hp) ?_
  rw [Finset.sum_comm]
  simp only [Graph.seam, sq, Finset.mul_sum]

/-- No mark is attached to the plane. -/
theorem attach_avoid (hw : W ⊆ M.side) :
    M.attach (fun A => if Disjoint A W then 1 else 0) =
      ∑ U ∈ M.side.powerset with W ⊆ U, M.full.markBlock U W * M.exterior U := by
  unfold attach
  rw [M.fold_avoid_sector hw (.inl rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hu := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  rw [M.front_sdiff hu, ← M.join_zero Finset.sdiff_subset Finset.sdiff_subset,
    exterior, mul_div_assoc]

/-- One site is attached while the marks are avoided. The exterior
correlation is extended by zero when the site itself was disclosed. -/
theorem pinAvoid_eq (hw : W ⊆ M.side) (hx : x ∈ M.side) :
    M.pinAvoid W x =
      ∑ U ∈ M.side.powerset with W ⊆ U, M.full.markBlock U W * M.exterior U *
        M.full.corrIn (M.both (M.side \ U) (M.side \ U)) x (M.flip x) := by
  unfold pinAvoid attach
  simp only [ite_and]
  rw [M.half.fold_zero_reached M.plane M.front x
    (fun B => if Disjoint (M.half.reached B M.plane) W then 1 else 0),
    M.fold_avoid_sector hw (.inr ⟨x, hx, rfl⟩), Finset.sum_div]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hu := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  rw [M.front_sdiff hu]
  by_cases h : x ∈ U
  · have hx' : x ∉ M.both (M.side \ U) (M.side \ U) :=
      fun hx' => (Finset.mem_sdiff.mp (M.both_subset_sdiff hu hx')).2 h
    have hz (t : Source V) (ht : t ∈ planeIndices M.plane) :
        M.half.Z ((M.side \ U) ∪ M.plane) (Current.vertex x + t) = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      by_contra hn
      have hxp := Finset.disjoint_left.mp M.disjoint hx
      have hzero := M.half.supportedIn_of_mass_ne_zero hn x (by simp [h, hxp])
      simp [Current.vertex, (mem_planeIndices.mp ht) x hxp] at hzero
    have hs : M.half.seam M.plane ((M.side \ U) ∪ M.plane) ((M.side \ U) ∪ M.plane)
        (Current.vertex x) (Current.vertex x) = 0 :=
      Finset.sum_eq_zero fun t ht => by simp [hz t ht]
    simp [hs, Graph.corrIn, hx']
  · have hs := Finset.mem_sdiff.mpr ⟨hx, h⟩
    have h₁ : x ∈ M.both (M.side \ U) (M.side \ U) :=
      M.mem_both.mpr (.inl (.inl hs))
    have h₂ : M.flip x ∈ M.both (M.side \ U) (M.side \ U) :=
      M.mem_both.mpr (.inr (by rwa [M.invol]))
    rw [M.seam_pair Finset.sdiff_subset Finset.sdiff_subset hs hs, Graph.corrIn,
      ite_eq_left ⟨h₁, h₂⟩, Graph.corr, exterior]
    have hpos := M.full.Z_pos (M.both (M.side \ U) (M.side \ U))
    field_simp

end FoldedGraph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
