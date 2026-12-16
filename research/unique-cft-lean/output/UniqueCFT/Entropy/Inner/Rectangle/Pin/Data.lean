module

public import UniqueCFT.Entropy.Partition.Record

/-! An ordered pair of guarded cuts in the two wings, with a common
unmeasured conditioning region. The retained wings include the cuts
and exclude the guards until all the observations have been restored. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Input to conditional cutting. Each guard may be a union of patches.
The two cuts on a side may overlap. -/
structure ConditionalCut (U : Finset ι) (S : Finset ι → Finset ι → ℝ)
    (A B J A' B' G H : Finset ι) (E F : Bool → Finset ι) (e : ℝ) : Prop where
  left : A ⊆ U
  right : B ⊆ U
  cond : J ⊆ U
  ab : Disjoint A B
  aj : Disjoint A J
  bj : Disjoint B J
  guard_left : G ⊆ U \ (A ∪ B ∪ J)
  guard_right : H ⊆ U \ (A ∪ B ∪ J)
  guards : Disjoint G H
  keep_left : A' ⊆ A
  keep_right : B' ⊆ B
  cut_left : ∀ i, E i ⊆ A'
  cut_right : ∀ i, F i ⊆ B'
  guard_cost_left : Budget U S G (B ∪ J) e
  guard_cost_right : Budget U S H (A ∪ J) e
  cut_cost_left : ∀ i, Budget U S (E i) (U \ (G ∪ A)) e
  cut_cost_right : ∀ i, Budget U S (F i) (U \ (H ∪ B)) e
  far_left : Budget U S (A \ A') ((A' \ (E true ∪ E false)) ∪ B ∪ J) e
  far_right : Budget U S (B \ B') ((B' \ (F true ∪ F false)) ∪ A ∪ J) e

end UniqueCFT.Entropy.Partition
