module

public import NonGaussianQFT.Fold.Law
public import NonGaussianQFT.Current.Mark

/-! The reflected deletion identity by disclosing the components attached to the plane. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

namespace Graph

variable (g : Graph V E) {P D : Finset V} {x y : V}

/-- At fixed plane sources both sectors have the same interior factor.
On the surviving set, multiplication by the correlation changes the first
color from the vacuum to the prescribed source pair. -/
private theorem two_delete_plane_corr (hP : P ⊆ D) (hx : x ∈ D) (hy : y ∈ D)
    {t : Source V} (ht : SupportedIn t P) :
    g.two D t t (fun n m => g.corrIn (D \ g.reached (occupied n ∪ occupied m) P) x y) =
    g.two D (pair x y + t) t (fun n m =>
      let S := g.reached (occupied n ∪ occupied m) P
      if x ∉ S ∧ y ∉ S then 1 else 0) := by
  rw [g.two_reached_sum hP t t (fun S _ _ => g.corrIn (D \ S) x y),
    g.two_reached_sum hP (pair x y + t) t (fun S _ _ => if x ∉ S ∧ y ∉ S then 1 else 0)]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hS
  have hsD := Finset.mem_powerset.mp hs
  have htS := ht.mono hp
  by_cases hxy : x ∉ S ∧ y ∉ S
  · have hx' := Finset.mem_sdiff.mpr ⟨hx, hxy.1⟩
    have hy' := Finset.mem_sdiff.mpr ⟨hy, hxy.2⟩
    have h₀ := g.two_reached_factor_source hp hsD htS (supportedIn_zero _) htS
      (supportedIn_zero _) (fun _ _ => g.corr (D \ S) x y)
    have h₁ := g.two_reached_factor_source hp hsD htS (supportedIn_pair hx' hy') htS
      (supportedIn_zero _) (fun _ _ => 1)
    simp only [add_zero, add_comm t (pair x y)] at h₀ h₁
    simp only [corrIn, ite_eq_left (And.intro hx' hy'), ite_eq_left hxy]
    rw [h₀, h₁, two_const_one]
    congr 1
    have hc (c : ℝ) : g.two (D \ S) 0 0 (fun _ _ => c) =
        g.Z (D \ S) 0 * g.Z (D \ S) 0 * c := by
      rw [← g.two_const_one]
      simp only [two, Finset.sum_mul, mul_one]
    rw [hc, corr]
    have hz := (g.Z_pos (D \ S)).ne'
    field_simp
  · simp [corrIn, hx, hy, hxy, two]

/-- After deleting the plane components the unnormalized vacuum average is
the difference of the same-side and opposite-side seam partition functions. -/
theorem fold_delete_corr (hP : P ⊆ D) (hx : x ∈ D) (hy : y ∈ D) :
    g.fold P D 0 0 (fun n m => g.corrIn (D \ g.reached (occupied n ∪ occupied m) P) x y) =
      g.seam P D D (pair x y) 0 - g.seam P D D (Current.vertex x) (Current.vertex y) := by
  rw [← g.fold_const_one, ← g.fold_pair_reached_eq_seam]
  unfold fold
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [zero_add]
  rw [g.two_delete_plane_corr hP hx hy (mem_planeIndices.mp ht)]
  unfold two
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  by_cases hn : g.mass D (pair x y + t) n = 0
  · simp [hn]
  by_cases hm : g.mass D t m = 0
  · simp [hm]
  have hsrc : g.source n + g.source m = pair x y := by
    rw [g.source_eq_of_mass_ne_zero hn, g.source_eq_of_mass_ne_zero hm]
    funext v
    exact CharTwo.add_cancel_right (pair x y v) (t v)
  have hxy := g.linked_of_source_add hsrc
  have he : x ∈ g.reached (occupied n ∪ occupied m) P ↔
      y ∈ g.reached (occupied n ∪ occupied m) P := by
    rw [g.mem_reached_iff, g.mem_reached_iff, g.cluster_eq_of_mem (g.mem_cluster.mpr hxy)]
  by_cases h : y ∈ g.reached (occupied n ∪ occupied m) P <;> simp [he, h]

end Graph

namespace FoldedGraph

variable (M : FoldedGraph V E)

/-- The surviving graph lies entirely on the positive side, where
the original and the half-graph partition functions agree. -/
private theorem corrIn_after_plane_delete (U : Finset E) (x y : V) :
    M.full.corrIn (M.side \ M.half.reached U M.plane) x y =
    M.half.corrIn (M.front \ M.half.reached U M.plane) x y := by
  have hset : M.front \ M.half.reached U M.plane = M.side \ M.half.reached U M.plane := by
    ext v
    simp only [front, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hv | hv, hn⟩
      · exact ⟨hv, hn⟩
      · exact (hn (M.half.subset_reached U _ hv)).elim
    · exact fun h => ⟨Or.inl h.1, h.2⟩
  rw [hset]
  simp only [Graph.corrIn, Graph.corr, M.inner _ Finset.sdiff_subset]

/-- Deleting the plane and its attached components in the folded vacuum
subtracts the reflected correlation from the original one. Equal labels are allowed. -/
theorem attach_corr {x y : V} (hx : x ∈ M.side) (hy : y ∈ M.side) :
    M.attach (fun A => M.full.corrIn (M.side \ A) x y) =
      M.pairValue x y - M.pairValue x (M.flip y) := by
  unfold attach
  simp_rw [M.corrIn_after_plane_delete]
  have hP : M.plane ⊆ M.front := Finset.subset_union_right
  have hx' : x ∈ M.front := Finset.mem_union_left _ hx
  have hy' : y ∈ M.front := Finset.mem_union_left _ hy
  rw [M.half.fold_delete_corr hP hx' hy']
  unfold front
  rw [M.seam_same (Finset.Subset.refl _) (Finset.Subset.refl _) hx hy,
    M.seam_pair (Finset.Subset.refl _) (Finset.Subset.refl _) hx hy, M.both_side, sub_div]
  rfl

end FoldedGraph

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
