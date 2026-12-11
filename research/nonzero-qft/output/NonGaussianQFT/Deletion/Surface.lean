module

public import NonGaussianQFT.Deletion.Dual
public import NonGaussianQFT.Grid.Limit
public import NonzeroQFT.BalancedSusceptibility

/-! A covariance potential prescribed on a finite separating surface controls
the interaction of the two sides by its full-lattice inverse energy. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter

namespace Lattice

/-- Every term in the loss of variance is nonnegative. For any two separated
sets, the deleted correlation is zero on their product. -/
private theorem variance_le_sub_separated (ν : CriticalState) {D U A B : Finset Site}
    (hD : D ⊆ U) (hA : A ⊆ U) (hB : B ⊆ U)
    {w : Profile} (hW : w.support ⊆ U) (hw : ∀ x, 0 ≤ w x)
    (hs : ∀ x ∈ A, ∀ y ∈ B, Grid.G D x y = 0) :
    (∑ x ∈ D, ∑ y ∈ D, w x * w y * Grid.G D x y) ≤
      cov ν w w - ∑ x ∈ A, ∑ y ∈ B, w x * w y * spinCorrelation ν (y - x) := by
  let L (x y : Site) := w x * w y * (spinCorrelation ν (y - x) - Grid.G D x y)
  have hL (x y : Site) : 0 ≤ L x y :=
    mul_nonneg (mul_nonneg (hw x) (hw y)) (sub_nonneg.mpr (Grid.G_le_spinCorrelation ν D x y))
  have he : (∑ x ∈ U, ∑ y ∈ U, L x y) =
      cov ν w w - ∑ x ∈ D, ∑ y ∈ D, w x * w y * Grid.G D x y := by
    rw [cov_eq, sum_pair_subset hW, sum_pair_subset hD]
    · simp only [L, mul_sub, Finset.sum_sub_distrib]
    · intro x y h
      rcases h with hx | hy
      · simp [Grid.G, hx]
      · simp [Grid.G, hy]
    · intro x y h
      rcases h with hx | hy
      · simp [Finsupp.notMem_support_iff.mp hx]
      · simp [Finsupp.notMem_support_iff.mp hy]
  rw [le_sub_comm, ← he]
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, L x y := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      simp only [L, hs x hx y hy, sub_zero]
    _ ≤ ∑ x ∈ A, ∑ y ∈ U, L x y := Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hB fun y _ _ => hL x y
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ =>
      Finset.sum_nonneg fun y _ => hL x y

/-- If the potential agrees with the covariance of w at every altered
coefficient, its inverse energy bounds the drop of full-lattice variance. -/
theorem HasEnergyBound.variance_sub_energy_le {ν : CriticalState} (h : HasEnergyBound ν)
    {S : Finset Site} {w z v : Profile} (hz : (w - z).support ⊆ S)
    (hv : ∀ x ∈ S, v x = ∑ y ∈ w.support, w y * spinCorrelation ν (x - y)) :
    cov ν w w - energy ν v ≤ cov ν z z := by
  have he : cov ν w (w - z) = dot (w - z) v := by
    rw [cov_eq, Finset.sum_comm, dot_eq]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hv x (hz hx), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ht := h.le_energy (w - z) v
  rw [← he] at ht
  simp only [map_sub, LinearMap.sub_apply, cov_symm ν z w] at ht
  linarith only [ht]

/-- If deletion of S disconnects A from B, the covariance between the two
parts of any nonnegative source is bounded by the inverse energy of a
potential matching the source covariance on S. -/
theorem HasEnergyBound.separated_le_energy {ν : CriticalState} (h : HasEnergyBound ν)
    (S A B : Finset Site) (w v : Profile) (hw : ∀ x, 0 ≤ w x)
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A, ∀ y ∈ B, Grid.G (box n \ S) x y = 0)
    (hv : ∀ x ∈ S, v x = ∑ y ∈ w.support, w y * spinCorrelation ν (x - y)) :
    (∑ x ∈ A, ∑ y ∈ B, w x * w y * spinCorrelation ν (y - x)) ≤ energy ν v := by
  let K := w.support ∪ S
  apply (sub_le_sub_iff_left (cov ν w w)).mp
  apply h.le_of_local_covariances (fun n => Grid.G (box n)) (Grid.tendsto_G_box ν) K
  filter_upwards [eventually_subset_box K, eventually_subset_box A, eventually_subset_box B,
    hs] with n hn ha hb hsep
  obtain ⟨z, hz, he, hvar⟩ := exists_grid_extension
    (Finset.sdiff_subset (s := box n) (t := S)) w
  have hW : w.support ⊆ box n := Finset.subset_union_left.trans hn
  have hsub : (w - z).support ⊆ S := by
    intro x hx
    have hxn : x ∈ box n := Finset.union_subset hW hz (Finsupp.support_sub hx)
    by_contra hxs
    exact Finsupp.mem_support_iff.mp hx (by
      rw [Finsupp.sub_apply, he x (Finset.mem_sdiff.mpr ⟨hxn, hxs⟩), sub_self])
  have hzK : z.support ⊆ K := by
    intro x hx
    by_cases hwx : x ∈ w.support
    · exact Finset.mem_union_left _ hwx
    apply Finset.mem_union_right
    apply hsub
    simpa [Finsupp.notMem_support_iff.mp hwx] using Finsupp.mem_support_iff.mp hx
  refine ⟨z, hzK, h.variance_sub_energy_le hsub hv, ?_⟩
  rw [sum_pair_subset hn]
  · exact hvar.trans (variance_le_sub_separated ν Finset.sdiff_subset ha hb hW hw hsep)
  · intro x y ho
    rcases ho with hx | hy
    · simp [Finsupp.notMem_support_iff.mp (mt (@hzK x) hx)]
    · simp [Finsupp.notMem_support_iff.mp (mt (@hzK y) hy)]

end Lattice

namespace Grid

/-- An oriented lattice edge changes the box radius by at most one. -/
private theorem neighbor_radius (e : BoxBond) :
    latticeRadius (boxBondTarget e) ≤ latticeRadius e.1 + 1 ∧
      latticeRadius e.1 ≤ latticeRadius (boxBondTarget e) + 1 := by
  constructor
  · refine Finset.sup_le_iff.mpr fun i hi => ?_
    have hx : (e.1 i).natAbs ≤ latticeRadius e.1 :=
      Finset.le_sup (f := fun j => (e.1 j).natAbs) hi
    simp only [boxBondTarget, Pi.add_apply, Pi.single_apply]
    split <;> omega
  · refine Finset.sup_le_iff.mpr fun i hi => ?_
    have hx : (boxBondTarget e i).natAbs ≤ latticeRadius (boxBondTarget e) :=
      Finset.le_sup (f := fun j => (boxBondTarget e j).natAbs) hi
    simp only [boxBondTarget, Pi.add_apply, Pi.single_apply] at hx ⊢
    split at hx <;> omega

/-- A missing box shell prevents a source current from linking its two sides. -/
theorem G_eq_zero_of_missing_radius {D : Finset Site} {r : ℕ} {x y : Site}
    (hD : ∀ z ∈ D, latticeRadius z ≠ r) (hx : latticeRadius x < r) (hy : r < latticeRadius y) :
    G D x y = 0 := by
  by_cases hxD : x ∈ D
  · by_cases hyD : y ∈ D
    · have hclosed (e : ↥(bonds D)) :
          (graph D).left e ∈ inside D (box r) ↔ (graph D).right e ∈ inside D (box r) := by
        simp only [mem_inside, mem_box_iff_latticeRadius_le, left_val, right_val]
        obtain ⟨h₁, h₂⟩ := neighbor_radius e.val
        obtain ⟨hl, hr⟩ := mem_bonds.mp e.property
        have h₃ := hD _ hl
        have h₄ := hD _ hr
        omega
      have hin : (⟨x, hxD⟩ : ↥D) ∈ inside D (box r) :=
        mem_inside.mpr (mem_box_iff_latticeRadius_le.mpr hx.le)
      rw [G_of_mem hxD hyD, RandomCurrent.Graph.corr]
      refine div_eq_zero_iff.mpr (Or.inl ?_)
      apply Finset.sum_eq_zero
      intro n _
      by_contra hn
      have hl := (graph D).linked_of_source ((graph D).source_eq_of_mass_ne_zero hn)
      have hout := (graph D).cluster_min hin (fun e _ => hclosed e) ((graph D).mem_cluster.mpr hl)
      exact hy.not_ge (mem_box_iff_latticeRadius_le.mp (mem_inside.mp hout))
    · simp [G, hyD]
  · simp [G, hxD]

end Grid

/-- A potential prescribed only on the box shell of radius r controls the
interaction of any nonnegative source strictly inside with its exterior. -/
theorem Lattice.HasEnergyBound.surface_le_energy {ν : CriticalState} (h : HasEnergyBound ν)
    (r : ℕ) (A B : Finset Site) (w v : Profile) (hw : ∀ x, 0 ≤ w x)
    (ha : ∀ x ∈ A, latticeRadius x < r) (hb : ∀ y ∈ B, r < latticeRadius y)
    (hv : ∀ x, latticeRadius x = r →
      v x = ∑ y ∈ w.support, w y * spinCorrelation ν (x - y)) :
    (∑ x ∈ A, ∑ y ∈ B, w x * w y * spinCorrelation ν (y - x)) ≤ energy ν v := by
  let S := (box r).filter (fun z => latticeRadius z = r)
  refine h.separated_le_energy S A B w v hw ?_ (fun x hx => hv x (Finset.mem_filter.mp hx).2)
  apply Eventually.of_forall
  intro n x hx y hy
  refine Grid.G_eq_zero_of_missing_radius ?_ (ha x hx) (hb y hy)
  intro z hz he
  exact (Finset.mem_sdiff.mp hz).2
    (Finset.mem_filter.mpr ⟨mem_box_iff_latticeRadius_le.mpr he.le, he⟩)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
