module

public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Split
public import UniqueCFT.Entropy.Partition.Block
import Mathlib.Tactic.Linarith

/-! Splitting any finite list of conditional information readings.
Each group pays one bound against the union of its predecessors.
The error can vary with the group. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U Z : Finset ι} {A B J : ℕ → Finset ι} {n : ℕ} {e : ℕ → ℝ}

theorem Law.conditional_split_many (h : Law U S) (hZ : Z ⊆ U)
    (hu : ∀ i < n, A i ∪ J i ∪ B i ⊆ U \ Z)
    (hc : ∀ i < n, Budget U S (A i ∪ J i ∪ B i)
      (prior A i ∪ prior J i ∪ prior B i) (e i)) :
    cmi (S Z) (prior A n) (prior J n) (prior B n) ≤
      ∑ i ∈ range n, (cmi (S Z) (A i) (J i) (B i) + e i) := by
  induction n with
  | zero => simp [cmi]
  | succ n ih =>
    have ha := ih (fun i hi => hu i (Nat.lt_succ_of_lt hi))
      (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have hs := hc n n.lt_succ_self
    have h₁ := h.conditional_split_at hZ _ _ _ _ _ _ hs.disjoint
    have h₂ := hs.bound Z hZ
    have hp : prior A n ∪ prior J n ∪ prior B n ⊆ U \ Z := by
      refine union_subset (union_subset (prior_subset ?_) (prior_subset ?_)) (prior_subset ?_)
      · exact fun i hi => (subset_union_left.trans subset_union_left).trans
          (hu i (Nat.lt_succ_of_lt hi))
      · exact fun i hi => (subset_union_right.trans subset_union_left).trans
          (hu i (Nat.lt_succ_of_lt hi))
      · exact fun i hi => subset_union_right.trans (hu i (Nat.lt_succ_of_lt hi))
    have hn := hu n n.lt_succ_self
    rw [show (A n ∪ J n ∪ B n) \ Z = A n ∪ J n ∪ B n by ext; grind,
      show (prior A n ∪ prior J n ∪ prior B n) \ Z = prior A n ∪ prior J n ∪ prior B n
        by ext; grind] at h₂
    rw [prior_succ,prior_succ,prior_succ,sum_range_succ]
    linarith only [ha,h₁,h₂]

end UniqueCFT.Entropy.Partition
