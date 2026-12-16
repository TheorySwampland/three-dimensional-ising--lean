module

public import UniqueCFT.Entropy.State

/-! Three-block spin coordinates and cylinder summation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory

variable {ι : Type*} [DecidableEq ι] {s t u M : Finset ι}

/-- Three disjoint blocks, with the union presented by an arbitrary
equal finite set. -/
def splitThree (hst : Disjoint s t) (hsu : Disjoint s u) (htu : Disjoint t u)
    (he : s ∪ t ∪ u = M) : Pattern M ≃ Pattern s × Pattern t × Pattern u :=
  (split (Finset.disjoint_union_right.mpr ⟨hst, hsu⟩)
    ((Finset.union_assoc _ _ _).symm.trans he)).trans
      ((Equiv.refl _).prodCongr (split htu rfl))

@[simp] theorem splitThree_readPattern (hst : Disjoint s t) (hsu : Disjoint s u)
    (htu : Disjoint t u) (he : s ∪ t ∪ u = M) (ω : ι → Bool) :
    splitThree hst hsu htu he (readPattern M ω) =
      (readPattern s ω, readPattern t ω, readPattern u ω) := rfl

theorem cylinder_splitThree_symm (hst : Disjoint s t) (hsu : Disjoint s u)
    (htu : Disjoint t u) (he : s ∪ t ∪ u = M)
    (x : Pattern s) (y : Pattern t) (z : Pattern u) :
    cylinder ((splitThree hst hsu htu he).symm (x, y, z)) =
      (cylinder x ∩ cylinder y) ∩ cylinder z := by
  ext ω
  change readPattern M ω = (splitThree hst hsu htu he).symm (x, y, z) ↔ _
  rw [Equiv.eq_symm_apply, splitThree_readPattern, Prod.mk.injEq, Prod.mk.injEq, ← and_assoc]
  rfl

theorem sum_three_cylinder (ν : ProbabilityMeasure (ι → Bool)) (s t u : Finset ι) :
    ∑ z : Pattern u, ∑ x : Pattern s, ∑ y : Pattern t,
      ν.toMeasure.real ((cylinder x ∩ cylinder y) ∩ cylinder z) = 1 := by
  have he (z : Pattern u) (x : Pattern s) (y : Pattern t) :
      (cylinder x ∩ cylinder y) ∩ cylinder z = (cylinder z ∩ cylinder x) ∩ cylinder y := by
    ac_rfl
  simp_rw [he, sum_inter_cylinder ν t
    ((measurableSet_cylinder _).inter (measurableSet_cylinder _)),
    sum_inter_cylinder ν s (measurableSet_cylinder _)]
  simpa using sum_inter_cylinder ν u MeasurableSet.univ

end UniqueCFT.Entropy
end
