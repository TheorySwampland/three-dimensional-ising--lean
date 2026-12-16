module

public import UniqueCFT.Lattice.GermJoin.Cover
public import UniqueCFT.Entropy.Transfer.GermField
import Mathlib.Tactic.Linarith

/-! Shrinking planar neighborhoods on a bounded window. The proof works
with the raw intersection of the bulk sigma algebras, using a common
measurable representative after passing through countably many widths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set Filter Metric MeasureTheory Bornology QFTModel.Ising3D
open Narrow Narrow.Germ

namespace Narrow.Germ

theorem edges_compact (c : ℂ) (l : ℝ) : IsCompact (edges c l) := by
  have hc (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun t => (⟨f t, g t⟩ : ℂ)) := by
    have he : (fun t => (⟨f t, g t⟩ : ℂ)) = fun t => (f t : ℂ) + g t * Complex.I := by
      funext t
      apply Complex.ext <;> simp
    rw [he]
    fun_prop
  unfold edges
  refine ((IsCompact.union ?_ ?_).union ?_).union ?_
  · exact isCompact_Icc.image (hc _ _ continuous_const continuous_id)
  · exact isCompact_Icc.image (hc _ _ continuous_const continuous_id)
  · exact isCompact_Icc.image (hc _ _ continuous_id continuous_const)
  · exact isCompact_Icc.image (hc _ _ continuous_id continuous_const)

theorem seams_compact {U : Set ℂ} {l : ℝ} (hU : IsBounded U) (hl : 0 < l) :
    IsCompact (seams hU hl) :=
  (cells hU hl).finite_toSet.isCompact_biUnion fun _ _ => edges_compact _ _

end Narrow.Germ

theorem Narrow.CurveCover.frontier_diff {A B : Set ℂ}
    (ha : CurveCover (frontier A)) (hb : CurveCover (frontier B)) :
    CurveCover (frontier (A \ B)) := by
  refine (ha.union hb).mono ?_
  rw [sdiff_eq]
  exact (frontier_inter_subset _ _).trans
    (union_subset_union inter_subset_left (inter_subset_right.trans (frontier_compl B).subset))

namespace Coupling

variable {U V : Set ℂ} {μ : FieldLaw} {f : TemperedField → ℝ}

/-- If a vector is measurable on every open thickening of a bounded
set, it is measurable on the germ of the set. -/
theorem germ_of_thickening (hU : IsBounded U)
    (hf : ∀ δ : ℝ, 0 < δ → AEStronglyMeasurable[localGerm (thickening δ U)] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm U] f μ.toMeasure := by
  rw [localGerm_eq hU, planeGerm]
  apply Entropy.Kosaki.ae_measurable_iInf
    (m := fun j => localField (germNeighborhood U j))
    (fun _ _ h => localField_mono (germNeighborhood_antitone U h))
  intro j
  have hd := half_pos (germWidth_pos j)
  apply (hf _ hd).mono
  refine (localGerm_le_planeGerm _).trans
    ((planeGerm_le_localField _ hd).trans (localField_mono ?_))
  intro y hy
  obtain ⟨_, ⟨x, hx, rfl⟩, hh⟩ := mem_thickening_iff.mp hy
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hx
  refine mem_thickening_iff.mpr ⟨_, ⟨z, hz, rfl⟩, ?_⟩
  have h : dist (planeLift x) (planeLift z) ≤ dist x z := lift_distance x z
  linarith only [hxz, hh, h, dist_triangle y (planeLift x) (planeLift z)]

/-- Use a Hilbert subspace inclusion without making any equality claim
about representatives on null sets. -/
theorem germ_of_lp_le (hf : MemLp f 2 μ.toMeasure)
    (hu : AEStronglyMeasurable[localGerm U] f μ.toMeasure)
    (he : lpMeas ℝ ℝ (localGerm U) 2 μ.toMeasure ≤ lpMeas ℝ ℝ (localGerm V) 2 μ.toMeasure) :
    AEStronglyMeasurable[localGerm V] f μ.toMeasure := by
  have hm : hf.toLp f ∈ lpMeas ℝ ℝ (localGerm U) 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hu.congr hf.coeFn_toLp.symm)
  exact (mem_lpMeas_iff_aestronglyMeasurable.mp (he hm)).congr hf.coeFn_toLp

end Coupling
end UniqueCFT
end
