module

public import NonGaussianQFT.Grid.Attach
public import NonGaussianQFT.Energy.Covariance
import NonGaussianQFT.Grid.LimitBox
import NonGaussianQFT.Deletion.DualEstimate

/-! The variance on the surviving positive half, averaged over the
plane-attached set. Its limit is the direct covariance minus the reflected
covariance, with both terms evaluated on the original lattice. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

namespace Grid

/-- The zero extension allows either endpoint to lie outside the box. -/
theorem attached_corr_of_pos (r : ℕ) {i : Fin 3} {x y : Site}
    (hxpos : 0 < x i) (hypos : 0 < y i) :
    attached r i (fun A => G ((box r).filter (fun z => 0 < z i) \ A) x y) =
      G (box r) x y - G (box r) x (reflectSite i y) := by
  by_cases hx : x ∈ box r
  · by_cases hy : y ∈ box r
    · exact attached_corr hx hy hxpos hypos
    · simp [G, hy, reflectSite_mem_box_iff]
  · simp [G, hx]

end Grid

namespace Lattice

open Filter
open scoped Topology

/-- The expected free variance in the open positive half after deleting
the sites connected to the plane. -/
def attachedVariance (r : ℕ) (i : Fin 3) (u : Profile) : ℝ :=
  Grid.attached r i fun A =>
    let D := (box r).filter (fun z => 0 < z i) \ A
    ∑ x ∈ D, ∑ y ∈ D, u x * u y * Grid.G D x y

/-- The kernel vanishes off the domain, while the profile vanishes off
its support. Either set gives the same double sum. -/
theorem sum_G_eq_sum_support (D : Finset Site) (u : Profile) :
    (∑ x ∈ D, ∑ y ∈ D, u x * u y * Grid.G D x y) =
      ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y * Grid.G D x y := by
  trans ∑ x ∈ D ∪ u.support, ∑ y ∈ D ∪ u.support, u x * u y * Grid.G D x y
  · apply sum_pair_subset Finset.subset_union_left
    intro x y h
    rcases h with hx | hy
    · simp [Grid.G, hx]
    · simp [Grid.G, hy]
  · symm
    apply sum_pair_subset Finset.subset_union_right
    intro x y h
    rcases h with hx | hy
    · simp [Finsupp.notMem_support_iff.mp hx]
    · simp [Finsupp.notMem_support_iff.mp hy]

/-- The finite folded identity for a signed source supported strictly
above the plane, including boxes that meet only part of its support. -/
theorem attachedVariance_eq (r : ℕ) (i : Fin 3) (u : Profile)
    (hu : ∀ x ∈ u.support, 0 < x i) :
    attachedVariance r i u =
      ∑ x ∈ u.support, ∑ y ∈ u.support,
        u x * u y * (Grid.G (box r) x y - Grid.G (box r) x (reflectSite i y)) := by
  simp only [attachedVariance, sum_G_eq_sum_support, Grid.attached_sum, Grid.attached_const_mul]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [Grid.attached_corr_of_pos r (hu x hx) (hu y hy)]

/-- No limit of the law of the attached set is needed. Each term in a
fixed finite sum converges by free-box convergence of the two-point function. -/
theorem tendsto_attached_variance (ν : CriticalState) (i : Fin 3) (u : Profile)
    (hu : ∀ x ∈ u.support, 0 < x i) :
    Tendsto (fun r => attachedVariance r i u) atTop (𝓝 (cov ν u u - cov ν u (mirror i u))) := by
  simp only [attachedVariance_eq _ i u hu, cov_eq, support_mirror, Finset.sum_map,
    Equiv.toEmbedding_apply, mirror_apply, reflectSite_invol, ← Finset.sum_sub_distrib, ← mul_sub]
  exact tendsto_finsetSum u.support fun x _ => tendsto_finsetSum u.support fun y _ =>
    ((Grid.tendsto_G_box ν x y).sub (Grid.tendsto_G_box ν x (reflectSite i y))).const_mul (u x * u y)

end Lattice
end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
