module

public import UniqueCFT.Entropy.Submodular
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-! Ordered telescoping for entropy increments. Simultaneous arrivals need no
convention in one-sided bounds, including bounds from a moving open disk. -/

@[expose] public section
namespace UniqueCFT.Entropy

open Finset

variable {ι β : Type*} [DecidableEq ι] [LinearOrder β]
    {S : Finset ι → ℝ} {A B : Finset ι} {clock : ι → β}

/-- Sites that enter strictly before the root. -/
def earlier (clock : ι → β) (A : Finset ι) (i : ι) : Finset ι :=
  A.filter (fun j => clock j < clock i)

/-- Sites that may have entered before the root under any tie breaking. -/
def earlierOrTied (clock : ι → β) (A : Finset ι) (i : ι) : Finset ι :=
  (A.erase i).filter (fun j => clock j ≤ clock i)

/-- A simultaneous choice of predecessor regions for all set functions.
The only ambiguity is the order within a time slice. -/
theorem exists_sweep_order (clock : ι → β) (A : Finset ι) :
    ∃ H : ι → Finset ι,
      (∀ i ∈ A, earlier clock A i ⊆ H i ∧ H i ⊆ earlierOrTied clock A i) ∧
      ∀ (S : Finset ι → ℝ) (B : Finset ι),
        S (B ∪ A) - S B = ∑ i ∈ A, increment S i (B ∪ H i) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨fun _ => ∅, by simp, by simp⟩
    obtain ⟨a,ha,hmax⟩ := A.exists_max_image clock hA
    obtain ⟨H, hH, he⟩ := ih (A.erase a) (erase_ssubset ha)
    let K := fun i => if i = a then A.erase a else H i
    have hK (i : ι) (hi : i ∈ A.erase a) : K i = H i :=
      ite_eq_right (mem_erase.mp hi).1
    refine ⟨K, ?_, ?_⟩
    · intro i hi
      by_cases hia : i = a
      · subst i
        rw [show K a = A.erase a from ite_eq_left rfl]
        constructor
        · intro j hj
          obtain ⟨hj,hlt⟩ := mem_filter.mp hj
          exact mem_erase.mpr ⟨ne_of_apply_ne clock hlt.ne, hj⟩
        · intro j hj
          exact mem_filter.mpr ⟨hj, hmax j (mem_erase.mp hj).2⟩
      have hi' := mem_erase.mpr ⟨hia,hi⟩
      rw [hK i hi']
      refine ⟨?_, (hH i hi').2.trans ?_⟩
      · intro j hj
        obtain ⟨hj,hlt⟩ := mem_filter.mp hj
        exact (hH i hi').1 (mem_filter.mpr
          ⟨mem_erase.mpr ⟨ne_of_apply_ne clock (hlt.trans_le (hmax i hi)).ne,hj⟩, hlt⟩)
      · intro j hj
        obtain ⟨hj,hle⟩ := mem_filter.mp hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, (mem_erase.mp hj).2⟩, hle⟩
    · intro S B
      rw [← sum_erase_add _ _ ha,
        sum_congr rfl (fun i hi => congrArg (fun A => increment S i (B ∪ A)) (hK i hi)),
        ← he, show K a = A.erase a from ite_eq_left rfl, increment, ← union_insert,
        insert_erase ha]
      abel

/-- Distinct entry times give the exact sum of strictly earlier increments. -/
theorem sweep_eq (S : Finset ι → ℝ) (B : Finset ι) (hinj : Set.InjOn clock A) :
    S (B ∪ A) - S B = ∑ i ∈ A, increment S i (B ∪ earlier clock A i) := by
  obtain ⟨H,hH,he⟩ := exists_sweep_order clock A
  rw [he]
  apply sum_congr rfl
  intro i hi
  have eq : H i = earlier clock A i := by
    refine Subset.antisymm ?_ (hH i hi).1
    intro j hj
    obtain ⟨hj,hle⟩ := mem_filter.mp ((hH i hi).2 hj)
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨hj, hle.lt_of_ne (fun h => hne (hinj hj hi h))⟩
  rw [eq]

/-- A conditioning region known to have arrived strictly before each new site
gives an upper bound, including in the presence of simultaneous arrivals. -/
theorem Submodular.sweep_le (h : Submodular S) (hd : Disjoint A B) (clock : ι → β)
    (R : ι → Finset ι) (hR : ∀ i ∈ A, R i ⊆ B ∪ earlier clock A i) :
    S (B ∪ A) - S B ≤ ∑ i ∈ A, increment S i (R i) := by
  obtain ⟨H,hH,he⟩ := exists_sweep_order clock A
  rw [he]
  apply sum_le_sum
  intro i hi
  apply h.increment_antitone ((hR i hi).trans (union_subset_union (Subset.refl _) (hH i hi).1))
  intro hm
  rcases mem_union.mp hm with hb | hh
  · exact disjoint_left.mp hd hi hb
  · exact notMem_erase i A (mem_filter.mp ((hH i hi).2 hh)).1

/-- A region containing all possible predecessors gives the reverse bound. -/
theorem Submodular.le_sweep (h : Submodular S) (A B : Finset ι) (clock : ι → β)
    (R : ι → Finset ι) (hR : ∀ i ∈ A, B ∪ earlierOrTied clock A i ⊆ R i)
    (hn : ∀ i ∈ A, i ∉ R i) :
    ∑ i ∈ A, increment S i (R i) ≤ S (B ∪ A) - S B := by
  obtain ⟨H,hH,he⟩ := exists_sweep_order clock A
  rw [he]
  apply sum_le_sum
  intro i hi
  exact h.increment_antitone
    ((union_subset_union (Subset.refl _) (hH i hi).2).trans (hR i hi)) (hn i hi)

end UniqueCFT.Entropy
