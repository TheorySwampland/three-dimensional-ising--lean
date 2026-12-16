module

public import IsingI.Marked.Definition

/-! Reveal the positive-side components of the avoided marks. On the event
that no such component reaches the plane, the attached set only uses the
remaining currents. The full hit observable survives this disclosure. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open Classical ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) {P U D W : Finset V}

omit [DecidableEq E] in
private theorem swap_reached (B : Finset E) (P W : Finset V) :
    Disjoint (g.reached B P) W ↔ Disjoint (g.reached B W) P := by
  simp only [Finset.disjoint_left, g.mem_reached, g.mem_cluster]
  constructor
  · rintro h z ⟨w, hw, hwz⟩ hz
    exact h ⟨z, hz, hwz.symm⟩ hw
  · rintro h w ⟨z, hz, hzw⟩ hw
    exact h ⟨w, hw, hzw.symm⟩ hz

/-- When the plane is in the exterior, deleting the marked components
leaves the full plane cluster unchanged. -/
theorem reached_cut {n m : State E} (hW : W ⊆ U) (hP : P ⊆ D \ U)
    (ho : occupied n ∪ occupied m ⊆ g.edges D)
    (hr : g.reached (occupied n ∪ occupied m) W = U) :
    g.reached (occupied n ∪ occupied m) P =
      g.reached (occupied (cut (g.edges (D \ U)) n) ∪
        occupied (cut (g.edges (D \ U)) m)) P := by
  have hs := ((g.reached_eq_iff_split hW ho).mp hr).1
  rw [Finset.union_comm (g.edges U)] at hs
  simpa only [occupied_cut, Finset.union_inter_distrib_right] using
    g.reached_inter_edges hP Finset.disjoint_sdiff.symm hs

private theorem disclose_two {t : Source V} (hW : W ⊆ U) (hU : U ⊆ D)
    (hP : P ⊆ D \ U) (ht : SupportedIn t P) (F : Finset V → ℝ) :
    g.two D t t (fun n m => if g.reached (occupied n ∪ occupied m) W = U
      then F (g.reached (occupied n ∪ occupied m) P) else 0) =
      g.markBlock U W * g.two (D \ U) t t
        (fun n m => F (g.reached (occupied n ∪ occupied m) P)) := by
  rw [← g.two_reached_factor hW hU (ht.mono hP) (ht.mono hP)
    (fun n m => F (g.reached (occupied n ∪ occupied m) P))]
  unfold Graph.two
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  by_cases hn : g.mass D t n = 0
  · simp [hn]
  by_cases hm : g.mass D t m = 0
  · simp [hm]
  have ho := Finset.union_subset (g.occupied_subset_of_mass_ne_zero hn)
    (g.occupied_subset_of_mass_ne_zero hm)
  by_cases hr : g.reached (occupied n ∪ occupied m) W = U
  · dsimp only
    rw [ite_eq_left hr, ite_eq_left hr, reached_cut g hW hP ho hr]
  · simp [hr]

variable (M : FoldedGraph V E)

private theorem front_records (W : Finset V) :
    (M.front.powerset.filter fun U => W ⊆ U).filter (fun U => Disjoint U M.plane) =
      M.side.powerset.filter (fun U => W ⊆ U) := by
  ext U
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨⟨hU, hw⟩, hd⟩ => ⟨?_, hw⟩, fun ⟨hs, hw⟩ =>
    ⟨⟨hs.trans Finset.subset_union_left, hw⟩, Disjoint.mono_left hs M.disjoint⟩⟩
  exact fun y hy => (Finset.mem_union.mp (hU hy)).resolve_right (Finset.disjoint_left.mp hd hy)

private theorem disclose_sector {t : Source V} (ht : t ∈ planeIndices M.plane)
    (hw : W ⊆ M.side) (F : Finset V → ℝ) :
    M.half.two M.front t t (fun n m =>
      let A := M.half.reached (occupied n ∪ occupied m) M.plane
      if Disjoint A W then F A else 0) =
    ∑ U ∈ M.side.powerset with W ⊆ U,
      M.full.markBlock U W * M.half.two (M.front \ U) t t
        (fun n m => F (M.half.reached (occupied n ∪ occupied m) M.plane)) := by
  simp only [swap_reached M.half _ M.plane W]
  rw [M.half.two_reached_sum (show W ⊆ M.front from hw.trans Finset.subset_union_left) t t
    (fun U n m => if Disjoint U M.plane then
      F (M.half.reached (occupied n ∪ occupied m) M.plane) else 0), ← front_records M W]
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun U hU => ?_
  obtain ⟨hU, hwU⟩ := Finset.mem_filter.mp hU
  by_cases hd : Disjoint U M.plane
  · have hu : U ⊆ M.side := fun y hy =>
      (Finset.mem_union.mp (Finset.mem_powerset.mp hU hy)).resolve_right
        (Finset.disjoint_left.mp hd hy)
    have hp : M.plane ⊆ M.front \ U := by
      rw [M.front_sdiff hu]
      exact Finset.subset_union_right
    have hr : M.half.markBlock U W = M.full.markBlock U W :=
      M.half.markBlock_eq_of_Z M.full hwU fun T hT => M.inner T (hT.trans hu) 0
    simp only [hd, ite_true]
    rw [disclose_two M.half hwU (Finset.mem_powerset.mp hU) hp (mem_planeIndices.mp ht) F, hr]
  · simp [hd, Graph.two]

/-- The conditional observable in the surviving positive half H and its
reflection, normalized by the full two-sided vacuum partition function. -/
def attachOn (H : Finset V) (F : Finset V → ℝ) : ℝ :=
  M.half.fold M.plane (H ∪ M.plane) 0 0
    (fun n m => F (M.half.reached (occupied n ∪ occupied m) M.plane)) /
      M.full.Z (M.both H H) 0

/-- Disintegration of arbitrary observables of the attached set, keeping
exactly the same marked avoidance event. -/
theorem attach_disclosure (hw : W ⊆ M.side) (F : Finset V → ℝ) :
    M.attach (fun A => if Disjoint A W then F A else 0) =
      ∑ U ∈ M.side.powerset with W ⊆ U,
        M.full.markBlock U W * M.exterior U * attachOn M (M.side \ U) F := by
  unfold FoldedGraph.attach Graph.fold
  simp only [zero_add]
  rw [Finset.sum_congr rfl (fun _ ht => disclose_sector M ht hw F), Finset.sum_comm,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hu := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  rw [← Finset.mul_sum, M.front_sdiff hu, attachOn, FoldedGraph.exterior, Graph.fold]
  simp only [zero_add]
  have hz := M.full.Z_pos (M.both (M.side \ U) (M.side \ U))
  have hv := M.vacuum_pos
  field_simp

/-- The joint event of a box hit and avoidance of all the given marks. -/
theorem hit_disclosure (hw : W ⊆ M.side) (T : Finset V) :
    M.attach (fun A => if ¬ Disjoint A T ∧ Disjoint A W then 1 else 0) =
      ∑ U ∈ M.side.powerset with W ⊆ U,
        M.full.markBlock U W * M.exterior U * foldHit M (M.side \ U) T := by
  have he (A : Finset V) :
      (if ¬ Disjoint A T ∧ Disjoint A W then (1 : ℝ) else 0) =
        if Disjoint A W then (if ¬ Disjoint A T then 1 else 0) else 0 := by
    by_cases h : Disjoint A W <;> simp [h]
  simp only [he]
  exact attach_disclosure M hw (fun A => if ¬ Disjoint A T then 1 else 0)

end IsingI.BoxHit
end
