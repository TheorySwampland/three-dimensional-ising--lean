module

public import UniqueCFT.Lattice.PlanePin
public import UniqueCFT.Entropy.Mutual.Plane

/-! Matrix entries of the pinned square-root state are the overlaps of
the corresponding rows of the three-block probability table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy MeasureTheory

variable {n : ℕ} {k U V M : Finset PlaneSite}

/-- Omitting the conditioning record recovers exactly the original box. -/
theorem planePinnedLaw_empty (hk : ∅ ⊆ planeBox n) (p : Pattern (∅ : Finset PlaneSite)) :
    planePinnedLaw hk p = planeBoxLaw n := by
  have he : cylinder p = Set.univ := by
    ext ω
    exact iff_true_intro (funext fun i => (Finset.notMem_empty i.val i.prop).elim)
  apply ProbabilityMeasure.toMeasure_injective
  rw [planePinnedLaw, ProbabilityMeasure.coe_mk, he, ProbabilityTheory.cond_univ]

variable (hk : k ⊆ planeBox n) (p : Pattern k)

theorem planePinnedJoint_apply (huv : Disjoint U V)
    (he : (planeBox n \ k) \ (U ∪ V) = M) (u : Pattern U) (v : Pattern V)
    (u' : Pattern U) (v' : Pattern V) :
    Mutual.finiteJoint (planePinnedLaw hk p) (planeBox n \ k) huv (u, v) (u', v') =
      ∑ m : Pattern M, Real.sqrt (planePinnedTable hk p u v m) *
        Real.sqrt (planePinnedTable hk p u' v' m) := by
  subst M
  simp only [Mutual.finiteJoint, Matrix.reindex_apply, Matrix.submatrix_apply,
    reduction_apply, cylinder_split_symm, planePinnedTable_eq]

theorem planePinnedTable_sum_middle (u : Pattern U) (v : Pattern V) (M : Finset PlaneSite) :
    ∑ m : Pattern M, planePinnedTable hk p u v m =
      (planePinnedLaw hk p).toMeasure.real (cylinder u ∩ cylinder v) := by
  simp_rw [planePinnedTable_eq]
  exact sum_inter_cylinder _ M ((measurableSet_cylinder u).inter (measurableSet_cylinder v))

theorem planePinnedTable_splitThree {A B C : Finset PlaneSite} (hab : Disjoint A B)
    (hac : Disjoint A C) (hbc : Disjoint B C) (he : A ∪ B ∪ C = M)
    (u : Pattern U) (v : Pattern V) (a : Pattern A) (b : Pattern B) (c : Pattern C) :
    planePinnedTable hk p u v ((splitThree hab hac hbc he).symm (a, b, c)) =
      (planePinnedLaw hk p).toMeasure.real
        ((cylinder u ∩ cylinder v) ∩ ((cylinder a ∩ cylinder b) ∩ cylinder c)) := by
  rw [planePinnedTable_eq, cylinder_splitThree_symm]

end UniqueCFT
end
