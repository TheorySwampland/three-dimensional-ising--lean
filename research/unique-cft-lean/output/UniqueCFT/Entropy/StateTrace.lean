module

public import UniqueCFT.Entropy.StateLimit
public import UniqueCFT.Entropy.SSA.Definition

/-!
# Compatibility of local density matrices

Tracing out a disjoint second region is exact as soon as the finite exterior
contains it. Traces therefore commute with the directed limits.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Filter MeasureTheory Matrix
open scoped Topology

variable {ι : Type*} [DecidableEq ι] {s t u v : Finset ι}
variable (ν : ProbabilityMeasure (ι → Bool))

theorem reduction_marginal (hd : Disjoint s t) (hu : s ∪ t = u) (hv : u ⊆ v)
    (x y : Pattern s) :
    reduction ν s (v \ s) x y = ∑ z : Pattern t,
      reduction ν u (v \ u) ((split hd hu).symm (x, z)) ((split hd hu).symm (y, z)) := by
  have htu : t ⊆ u := hu ▸ Finset.subset_union_right
  have hd' : Disjoint t (v \ u) := disjoint_sdiff_self_right.mono_left htu
  have hu' : t ∪ v \ u = v \ s := by
    subst u
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hit := fun (h : i ∈ t) => hv (Finset.mem_union_right s h)
    have hi := fun (h : i ∈ t) => Finset.disjoint_right.mp hd h
    tauto
  rw [reduction_split ν hd' hu']
  simp only [reduction_apply, cylinder_split_symm]

theorem localState_marginal (hd : Disjoint s t) (hu : s ∪ t = u)
    (x y : Pattern s) :
    localState ν s x y = ∑ z : Pattern t,
      localState ν u ((split hd hu).symm (x, z)) ((split hd hu).symm (y, z)) := by
  apply tendsto_nhds_unique (tendsto_reduction_apply ν x y)
  refine (tendsto_finsetSum Finset.univ (fun z _ =>
    tendsto_reduction_apply ν ((split hd hu).symm (x, z))
      ((split hd hu).symm (y, z)))).congr' ?_
  filter_upwards [eventually_ge_atTop u] with v hv
  exact (reduction_marginal ν hd hu hv x y).symm

/-- Consistency for tracing out the right tensor factor. -/
theorem traceRight_localState (hd : Disjoint s t) (hu : s ∪ t = u) :
    traceRight (Matrix.reindex (split hd hu) (split hd hu) (localState ν u)) =
      localState ν s := by
  ext x y
  exact (localState_marginal ν hd hu x y).symm

theorem split_symm_swap (hd : Disjoint s t) (hu : s ∪ t = u)
    (x : Pattern s) (y : Pattern t) :
    (split hd.symm ((Finset.union_comm _ _).trans hu)).symm (y, x) =
      (split hd hu).symm (x, y) := by
  apply (split hd hu).injective
  rw [Equiv.apply_symm_apply]
  exact congrArg Prod.swap
    ((split hd.symm ((Finset.union_comm _ _).trans hu)).apply_symm_apply (y, x))

/-- Consistency for tracing out the left tensor factor. -/
theorem traceLeft_localState (hd : Disjoint s t) (hu : s ∪ t = u) :
    traceLeft (Matrix.reindex (split hd hu) (split hd hu) (localState ν u)) =
      localState ν t := by
  ext x y
  rw [localState_marginal ν hd.symm ((Finset.union_comm _ _).trans hu) x y]
  simp only [traceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply, split_symm_swap hd hu]

end UniqueCFT.Entropy
end
