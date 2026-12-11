module

public import NonGaussianQFT.Current.CostAvoid
import NonGaussianQFT.Current.Cluster

/-! Comparison of a hit in two independent trials with joining in the
two sourced currents. Expose the component of the first sourced current.
On its exterior, the complementary events differ only in the domain of a
vacuum current. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- The observable sees only the exterior of the first component, and the
current restricted to that exterior. -/
private def exteriorAverage (D : Finset V) (a b : V) (F : Finset V → State E → ℝ) : ℝ :=
  ∑ n, g.mass D (pair a b) n *
    let R := D \ g.cluster (occupied n) a
    F R (cut (g.edges R) n)

private theorem exteriorAverage_eq {D : Finset V} {a b : V} (ha : a ∈ D)
    (F : Finset V → State E → ℝ) :
    g.exteriorAverage D a b F =
      ∑ S ∈ D.powerset with a ∈ S ∧ b ∈ S, g.singleBlock S a (pair a b) *
        ∑ m, g.mass (D \ S) 0 m * F (D \ S) m := by
  let L := D.powerset.filter fun S => a ∈ S ∧ b ∈ S
  calc
    _ = ∑ S ∈ L, ∑ n, g.mass D (pair a b) n *
        (if g.cluster (occupied n) a = S then F (D \ S) (cut (g.edges (D \ S)) n) else 0) := by
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum]
      by_cases hn : g.mass D (pair a b) n = 0
      · simp only [hn, zero_mul]
      have hD := g.cluster_subset (g.occupied_subset_of_mass_ne_zero hn) ha
      have hb := g.mem_cluster.mpr (g.linked_of_source (g.source_eq_of_mass_ne_zero hn))
      have hL : g.cluster (occupied n) a ∈ L := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hD, g.mem_cluster_self _ _, hb⟩
      rw [Finset.sum_ite_eq, ite_eq_left hL]
    _ = _ := by
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨hS, haS, hbS⟩ := Finset.mem_filter.mp hS
      simpa only [add_zero] using! g.singleBlock_factor haS (Finset.mem_powerset.mp hS)
        (supportedIn_pair haS hbS) (supportedIn_zero _) (F (D \ S))

/-- In the absence of a join, removing the first component leaves the second
one unchanged. Conversely, a component remaining outside after removal is
already closed under all the removed edges. -/
private theorem confined_cut_iff {D : Finset V} {a c : V} {n r : State E}
    (hc : c ∈ D) (hn : occupied n ⊆ g.edges D) (hr : occupied r ⊆ g.edges D) :
    let R := D \ g.cluster (occupied n) a
    g.root c r (cut (g.edges R) n) ⊆ R ↔ c ∉ g.root a n r := by
  let S := g.cluster (occupied n) a
  let R := D \ S
  let K := g.root c r (cut (g.edges R) n)
  constructor
  · intro h hc'
    have hK : g.root c n r ⊆ K := by
      refine g.cluster_min (g.mem_cluster_self _ _) ?_
      intro e he
      rcases Finset.mem_union.mp he with hen | her
      · have hside : g.left e ∈ S ↔ g.right e ∈ S := g.cluster_closed a hen
        by_cases hl : g.left e ∈ S
        · exact iff_of_false (fun hx => (Finset.mem_sdiff.mp (h hx)).2 hl)
            (fun hx => (Finset.mem_sdiff.mp (h hx)).2 (hside.mp hl))
        obtain ⟨hlD, hrD⟩ := g.mem_edges.mp (hn hen)
        have heR : e ∈ g.edges R := g.mem_edges.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hlD, hl⟩, Finset.mem_sdiff.mpr ⟨hrD, mt hside.mpr hl⟩⟩
        have hecut : e ∈ occupied (cut (g.edges R) n) := by
          rw [occupied_cut]
          exact Finset.mem_inter.mpr ⟨hen, heR⟩
        exact g.cluster_closed c (Finset.mem_union_right _ hecut)
      · exact g.cluster_closed c (Finset.mem_union_left _ her)
    have hac : a ∈ g.root c n r := g.mem_cluster.mpr (g.mem_cluster.mp hc').symm
    exact (Finset.mem_sdiff.mp (h (hK hac))).2 (g.mem_cluster_self _ _)
  · intro h x hx
    have hu : occupied r ∪ occupied (cut (g.edges R) n) ⊆ occupied n ∪ occupied r := by
      rw [occupied_cut]
      exact Finset.union_subset Finset.subset_union_right
        (Finset.inter_subset_left.trans Finset.subset_union_left)
    have hcx := (g.mem_cluster.mp hx).mono hu
    refine Finset.mem_sdiff.mpr
      ⟨g.cluster_subset (Finset.union_subset hn hr) hc (g.mem_cluster.mpr hcx), ?_⟩
    intro hax
    exact h (g.mem_cluster.mpr
      (((g.mem_cluster.mp hax).mono Finset.subset_union_left).trans hcx.symm))

private def confinedWeight (D R : Finset V) (c d : V) (s : State E) : ℝ :=
  ∑ r, g.mass D (pair c d) r * (if g.root c r s ⊆ R then (1 : ℝ) else 0)

private theorem sum_confinedWeight (D R : Finset V) (c d : V) :
    (∑ s, g.mass R 0 s * g.confinedWeight D R c d s) = g.confinedMass D R R c d := by
  simp only [confinedWeight, confinedMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem twice_joinedMass_eq {D : Finset V} {a b c d : V} (hc : c ∈ D) :
    2 * g.joinedMass D a b c d * g.Z D 0 ^ 2 =
      g.exteriorAverage D a b (fun R s =>
        2 * (g.Z D (pair c d) - g.confinedWeight D R c d s) * g.Z D 0 ^ 2) := by
  unfold joinedMass two exteriorAverage
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : g.mass D (pair a b) n = 0
  · simp only [hn, zero_mul, Finset.sum_const_zero, mul_zero]
  let R := D \ g.cluster (occupied n) a
  let s := cut (g.edges R) n
  have he :
      (∑ r, g.mass D (pair a b) n * g.mass D (pair c d) r *
        (if c ∈ g.root a n r then (1 : ℝ) else 0)) =
      g.mass D (pair a b) n * (g.Z D (pair c d) - g.confinedWeight D R c d s) := by
    unfold Z confinedWeight
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : g.mass D (pair c d) r = 0
    · simp [hr]
    have hcut : g.root c r s ⊆ R ↔ c ∉ g.root a n r :=
      g.confined_cut_iff hc (g.occupied_subset_of_mass_ne_zero hn)
        (g.occupied_subset_of_mass_ne_zero hr)
    by_cases h : c ∈ g.root a n r <;> simp [hcut, h]
  rw [he]
  dsimp only [s, R]
  ring

private theorem hitMass_eq_exterior {D : Finset V} {a b c d : V} (hc : c ∈ D) :
    g.hitMass D a b c d = g.exteriorAverage D a b (fun R _ =>
      (g.Z D (pair c d) * g.Z D 0 - g.confinedMass D D R c d) * g.Z D 0) := by
  unfold hitMass trials exteriorAverage
  rw [two]
  refine Finset.sum_congr rfl fun n _ => ?_
  let R := D \ g.cluster (occupied n) a
  have hi : g.two D (pair c d) 0 (fun r s => if g.Hit a c n r s then 1 else 0) =
      g.Z D (pair c d) * g.Z D 0 - g.confinedMass D D R c d := by
    unfold two Z confinedMass
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hr : g.mass D (pair c d) r = 0
    · simp [hr]
    by_cases hs : g.mass D 0 s = 0
    · simp [hs]
    have hD : g.root c r s ⊆ D := g.cluster_subset
      (Finset.union_subset (g.occupied_subset_of_mass_ne_zero hr)
        (g.occupied_subset_of_mass_ne_zero hs)) hc
    have hmiss : g.root c r s ⊆ R ↔ ¬ g.Hit a c n r s := by
      rw [Hit, not_not]
      exact ⟨fun h => Finset.disjoint_right.mpr fun _ hx => (Finset.mem_sdiff.mp (h hx)).2,
        fun h _ hx => Finset.mem_sdiff.mpr ⟨hD hx, Finset.disjoint_right.mp h hx⟩⟩
    by_cases h : g.Hit a c n r s <;> simp [hmiss, h]
  simp only [hi, ← Finset.sum_mul, ← Finset.mul_sum, ← Z.eq_def]
  dsimp only [R]
  ring

private theorem exterior_cost_le {D R : Finset V} (h : R ⊆ D) (c d : V) :
    (∑ s, g.mass R 0 s *
      ((g.Z D (pair c d) * g.Z D 0 - g.confinedMass D D R c d) * g.Z D 0)) ≤
    ∑ s, g.mass R 0 s *
      (2 * (g.Z D (pair c d) - g.confinedWeight D R c d s) * g.Z D 0 ^ 2) := by
  have he (s : State E) :
      g.mass R 0 s * (2 * (g.Z D (pair c d) - g.confinedWeight D R c d s) * g.Z D 0 ^ 2) =
      2 * (g.mass R 0 s * g.Z D (pair c d) - g.mass R 0 s * g.confinedWeight D R c d s) *
        g.Z D 0 ^ 2 := by ring
  simp only [he, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_confinedWeight, ← Z.eq_def]
  linear_combination mul_le_mul_of_nonneg_left (g.confinedMass_mixed_le h c d) (g.Z_pos D).le

/-- The mass of a hit is at most twice the mass of a join, after supplying
the two vacuum partition factors. No positivity of either pair correlation
is required. -/
theorem hitMass_le {D : Finset V} {a b c d : V}
    (ha : a ∈ D) (_hb : b ∈ D) (hc : c ∈ D) (_hd : d ∈ D) :
    g.hitMass D a b c d ≤ 2 * g.joinedMass D a b c d * g.Z D 0 ^ 2 := by
  rw [g.hitMass_eq_exterior hc, g.twice_joinedMass_eq hc,
    g.exteriorAverage_eq ha, g.exteriorAverage_eq ha]
  exact Finset.sum_le_sum fun S _ =>
    mul_le_mul_of_nonneg_left (g.exterior_cost_le Finset.sdiff_subset c d)
      (g.singleBlock_nonneg _ _ _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
