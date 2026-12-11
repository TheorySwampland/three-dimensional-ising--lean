module

public import NonGaussianQFT.Fold.Law
import NonGaussianQFT.Fold.Domain
import NonGaussianQFT.Current.MarkCongr

/-! Moving the reflected endpoint. The two plane parity indices form a
common coordinate system for the full and restricted pairings. Disclosing
the marked components in one half identifies the restricted vector, which
is bounded entrywise by the corresponding unrestricted vector. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.FoldedGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (M : FoldedGraph V E)

private def parityPairs : Finset (Source V × Source V) :=
  planeIndices M.plane ×ˢ planeIndices M.plane

/-- Each coordinate contains one sourced half-current and one vacuum
half-current, with their respective parity indices on the plane. -/
private def halfVector (D : Finset V) (x : V) (i : Source V × Source V) : ℝ :=
  M.half.Z D (Current.vertex x + i.1) * M.half.Z D i.2 / M.vacuum

private def restrictedVector (W : Finset V) (x : V) (i : Source V × Source V) : ℝ :=
  M.half.two M.front (Current.vertex x + i.1) i.2 (fun n m =>
    if M.half.reached (occupied n ∪ occupied m) W ⊆ M.side then 1 else 0) / M.vacuum

private theorem restrictedVector_nonneg (W : Finset V) (x : V) (i : Source V × Source V) :
    0 ≤ M.restrictedVector W x i := by
  refine div_nonneg (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (M.half.mass_nonneg _ _ _) (M.half.mass_nonneg _ _ _)) ?_)
    M.vacuum_pos.le
  dsimp only
  split <;> norm_num

private theorem restrictedVector_le (W : Finset V) (x : V) (i : Source V × Source V) :
    M.restrictedVector W x i ≤ M.halfVector M.front x i := by
  unfold restrictedVector halfVector
  rw [← M.half.two_const_one]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (M.half.mass_nonneg _ _ _) (M.half.mass_nonneg _ _ _))) M.vacuum_pos.le
  dsimp only
  split <;> norm_num

/-- Joining across the plane for each color, allowing a deletion on the first
side of the pairing. -/
private theorem halfVector_pair {S : Finset V} {x y : V} (hS : S ⊆ M.side)
    (hx : x ∈ S) (hy : y ∈ M.side) :
    (∑ i ∈ M.parityPairs, M.halfVector (S ∪ M.plane) x i * M.halfVector M.front y i) =
      M.full.Z (M.both S M.side) (pair x (M.flip y)) * M.full.Z (M.both S M.side) 0 /
        M.vacuum ^ 2 := by
  rw [← M.seam_pair hS (Finset.Subset.refl M.side) hx hy, M.join_zero hS (Finset.Subset.refl _)]
  simp only [parityPairs, Finset.sum_product, halfVector, front, Graph.seam, zero_add]
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun u _ => by ring

private theorem halfVector_pair_full {x y : V} (hx : x ∈ M.side) (hy : y ∈ M.side) :
    (∑ i ∈ M.parityPairs, M.halfVector M.front x i * M.halfVector M.front y i) =
      M.pairValue x (M.flip y) := by
  refine (M.halfVector_pair (Finset.Subset.refl _) hx hy).trans ?_
  rw [M.both_side,
    pairValue, Graph.corr, vacuum]
  have hz := M.full.Z_pos Finset.univ
  field_simp

/-- A single label with additional plane sources must reach the plane, hence
cannot lie in any marked component confined strictly to the side. -/
private theorem notMem_reached_of_confined {W : Finset V} {x : V} {t : Source V}
    {n m : State E} (ht : t ∈ planeIndices M.plane)
    (hn : M.half.source n = Current.vertex x + t)
    (h : M.half.reached (occupied n ∪ occupied m) W ⊆ M.side) :
    x ∉ M.half.reached (occupied n ∪ occupied m) W := by
  have hp : x ∈ M.half.reached (occupied n ∪ occupied m) M.plane :=
    M.half.mem_reached_of_source_vertex_add ht hn Finset.subset_union_left
  intro hx
  apply M.half.mem_reached_iff.mp hp
  refine Finset.disjoint_left.mpr fun y hy => Finset.disjoint_left.mp M.disjoint (h ?_)
  rw [M.half.mem_reached_iff, M.half.cluster_eq_of_mem hy]
  exact M.half.mem_reached_iff.mp hx

private def retained (W : Finset V) (x : V) : Finset (Finset V) :=
  (M.side.powerset.filter fun U => W ⊆ U).filter fun U => x ∉ U

/-- Reveal the marked components before carrying out the sum over either
of the two plane indices. Their internal mass is the full-graph mass. -/
private theorem restrictedVector_eq_sum (W : Finset V) {x : V} (hx : x ∈ M.side)
    {i : Source V × Source V} (hi : i ∈ M.parityPairs) :
    M.restrictedVector W x i = ∑ U ∈ M.retained W x, M.full.markBlock U W *
      M.halfVector (M.front \ U) x i := by
  obtain ⟨ht, hu⟩ := Finset.mem_product.mp hi
  calc
    _ = ∑ U ∈ M.retained W x, M.half.two M.front (Current.vertex x + i.1) i.2 (fun n m =>
        if M.half.reached (occupied n ∪ occupied m) W = U then 1 else 0) / M.vacuum := by
      unfold restrictedVector Graph.two
      rw [← Finset.sum_div]
      congr 1
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, Finset.sum_ite_eq]
      by_cases hn : M.half.mass M.front (Current.vertex x + i.1) n = 0
      · simp only [hn, zero_mul]
      have hiff : M.half.reached (occupied n ∪ occupied m) W ∈ M.retained W x ↔
          M.half.reached (occupied n ∪ occupied m) W ⊆ M.side := by
        simp only [retained, Finset.mem_filter, Finset.mem_powerset, M.half.subset_reached,
          and_true]
        exact ⟨And.left, fun h => ⟨h, M.notMem_reached_of_confined ht
          (M.half.source_eq_of_mass_ne_zero hn) h⟩⟩
      simp only [hiff]
    _ = _ := by
      refine Finset.sum_congr rfl fun U hU => ?_
      obtain ⟨hU, hxU⟩ := Finset.mem_filter.mp hU
      obtain ⟨hU, hw⟩ := Finset.mem_filter.mp hU
      have hside := Finset.mem_powerset.mp hU
      have hfront : U ⊆ M.front := hside.trans Finset.subset_union_left
      have hplane : M.plane ⊆ M.front \ U := by
        rw [M.front_sdiff hside]
        exact Finset.subset_union_right
      have hpx : x ∈ M.front \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx, hxU⟩
      have hsrc := (vertex_supported hpx).add ((mem_planeIndices.mp ht).mono hplane)
      have hmark := M.half.markBlock_eq_of_Z M.full hw (fun T hT => M.inner T (hT.trans hside) 0)
      rw [M.half.two_reached_factor_const hw hfront hsrc ((mem_planeIndices.mp hu).mono hplane),
        hmark, halfVector]
      ring

/-- Joining one restricted and one unrestricted vector gives precisely the
correlation weighted by the marked-component law and the side restriction. -/
private theorem restricted_eq_pair (W : Finset V) {x y : V} (hx : x ∈ M.side) (hy : y ∈ M.side) :
    M.restricted W x y =
      ∑ i ∈ M.parityPairs, M.restrictedVector W x i * M.halfVector M.front y i := by
  symm
  calc
    _ = ∑ i ∈ M.parityPairs, (∑ U ∈ M.retained W x, M.full.markBlock U W *
        M.halfVector (M.front \ U) x i) * M.halfVector M.front y i :=
      Finset.sum_congr rfl fun i hi => by rw [M.restrictedVector_eq_sum W hx hi]
    _ = ∑ U ∈ M.retained W x, M.full.markBlock U W * ∑ i ∈ M.parityPairs,
        M.halfVector (M.front \ U) x i * M.halfVector M.front y i := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      unfold restricted retained
      refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) ?_ ?_
      · intro U hu
        obtain ⟨hU, hn⟩ := Finset.mem_sdiff.mp hu
        have hxu : x ∈ U := by
          by_contra h
          exact hn (Finset.mem_filter.mpr ⟨hU, h⟩)
        simp [Graph.corrIn, hxu]
      · intro U hu
        obtain ⟨hU, hxu⟩ := Finset.mem_filter.mp hu
        have hside := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
        have hxs : x ∈ M.side \ U := Finset.mem_sdiff.mpr ⟨hx, hxu⟩
        have hxd : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxu⟩
        have hyd : M.flip y ∈ Finset.univ \ U := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun h => M.opposite y hy (hside h)⟩
        rw [M.front_sdiff hside, M.halfVector_pair Finset.sdiff_subset hxs hy,
          M.both_sdiff_left hside, Graph.vacancy, Graph.corrIn, ite_eq_left ⟨hxd, hyd⟩,
          Graph.corr, vacuum]
        have hz := M.full.Z_pos (Finset.univ \ U)
        field_simp

private theorem restrictedVector_norm_le (W : Finset V) {x : V} (hx : x ∈ M.side) :
    (∑ i ∈ M.parityPairs, M.restrictedVector W x i ^ 2) ≤ M.pairValue x (M.flip x) := by
  rw [← M.halfVector_pair_full hx hx]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq]
  exact pow_le_pow_left₀ (M.restrictedVector_nonneg W x i) (M.restrictedVector_le W x i) 2

private theorem halfVector_distance {y z : V} (hy : y ∈ M.side) (hz : z ∈ M.side) :
    (∑ i ∈ M.parityPairs, (M.halfVector M.front y i - M.halfVector M.front z i) ^ 2) =
      M.pairValue y (M.flip y) + M.pairValue z (M.flip z) - 2 * M.pairValue y (M.flip z) := by
  rw [← M.halfVector_pair_full hy hy, ← M.halfVector_pair_full hz hz,
    ← M.halfVector_pair_full hy hz, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Moving a reflected endpoint is controlled by the unrestricted distance
between the two corresponding vectors of half-current partition sums. -/
theorem restricted_move {W : Finset V} {x y z : V} (_hw : W ⊆ M.side) (hx : x ∈ M.side)
    (hy : y ∈ M.side) (hz : z ∈ M.side) :
    (M.restricted W x y - M.restricted W x z) ^ 2 ≤ M.pairValue x (M.flip x) *
      (M.pairValue y (M.flip y) + M.pairValue z (M.flip z) - 2 * M.pairValue y (M.flip z)) := by
  rw [M.restricted_eq_pair W hx hy, M.restricted_eq_pair W hx hz, ← M.halfVector_distance hy hz,
    ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine (Finset.sum_mul_sq_le_sq_mul_sq M.parityPairs (M.restrictedVector W x)
    (fun i => M.halfVector M.front y i - M.halfVector M.front z i)).trans ?_
  exact mul_le_mul_of_nonneg_right (M.restrictedVector_norm_le W hx)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.FoldedGraph
end
