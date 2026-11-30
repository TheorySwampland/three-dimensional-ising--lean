module

public import NonzeroQFT.ContactWickMass
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi

/-! Restricting a near-pair sum to tuples in a finite site set. -/

@[expose] public section
namespace NonzeroQFT

open scoped Classical in
/-- A nonnegative weight on any finite family of nearby tuples is bounded by its
near-pair mass on the finite site set containing all the coordinates. -/
theorem sum_le_compact_near_sum {I Site : Type*} [Fintype I] [DecidableEq I]
    (V : Finset Site) (A : Finset (I → Site)) (near : Site → Site → Prop)
    (W : (I → Site) → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hA : ∀ z ∈ A, (∀ i, z i ∈ V) ∧ hasNearPair near z) :
    (∑ z ∈ A, W z) ≤ ∑ z : I → ↥V,
      if hasNearPair (fun x y : ↥V => near x.val y.val) z then W (fun i => (z i).val) else 0 := by
  let lift : ↥A ↪ (I → ↥V) :=
    ⟨fun z i => ⟨z.val i, (hA z.val z.property).1 i⟩,
      fun z w h => Subtype.ext (funext fun i => congrArg (fun t => (t i).val) h)⟩
  let weight (z : I → ↥V) : ℝ :=
    if hasNearPair (fun x y : ↥V => near x.val y.val) z then W (fun i => (z i).val) else 0
  change (∑ z ∈ A, W z) ≤ ∑ z, weight z
  calc
    (∑ z ∈ A, W z) = ∑ z ∈ A.attach.map lift, weight z := by
      rw [Finset.sum_map, ← Finset.sum_attach A W]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : hasNearPair (fun x y : ↥V => near x.val y.val) (lift z) :=
        (hA z.val z.property).2
      exact (ite_eq_left hz).symm
    _ ≤ ∑ z, weight z :=
      Finset.sum_le_univ_sum_of_nonneg fun z => by
        unfold weight
        split_ifs
        · exact hW _
        · exact le_rfl

end NonzeroQFT
end
