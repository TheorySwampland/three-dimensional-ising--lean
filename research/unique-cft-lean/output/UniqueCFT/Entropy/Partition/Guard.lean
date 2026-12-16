module

public import UniqueCFT.Entropy.Partition.Record
import Mathlib.Tactic.Linarith

/-! The four rounds of the partition measurement. Each cut needs the
buffer provided by its own guards only. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι κ : Type*} [DecidableEq ι]

/-- External guards and through-cuts for a single wing. -/
structure Guarded (U : Finset ι) (S : Finset ι → Finset ι → ℝ) (A B : Finset ι)
    (J : Finset κ) (D E : κ → Finset ι) (g e : ℝ) : Prop where
  guard_sub : ∀ j ∈ J, D j ⊆ U
  guard_disjoint : ∀ j ∈ J, Disjoint (D j) A
  guard_cost : ∀ j ∈ J, Budget U S (D j) B g
  cut_sub : ∀ j ∈ J, E j ⊆ A
  cut_cost : ∀ j ∈ J, Budget U S (E j) (U \ (D j ∪ A)) e

/-- The final record set, independent of measurement order. -/
def records (J : Finset κ) (D E D' E' : κ → Finset ι) : Finset ι :=
  J.biUnion D ∪ J.biUnion D' ∪ J.biUnion E ∪ J.biUnion E'

variable {U A B : Finset ι} {S : Finset ι → Finset ι → ℝ} {J : Finset κ}
    {D E D' E' : κ → Finset ι} {g e : ℝ}

theorem Guarded.guards_subset (p : Guarded U S A B J D E g e) :
    J.biUnion D ⊆ U := biUnion_subset.mpr p.guard_sub

theorem Guarded.cuts_subset (p : Guarded U S A B J D E g e) (hA : A ⊆ U) :
    J.biUnion E ⊆ U := (biUnion_subset.mpr p.cut_sub).trans hA

/-- Read both sets of exterior guards before either set of cuts. No site
count along the touching faces appears in the resulting estimate. -/
theorem Law.read_both (h : Law U S) (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A B)
    (p : Guarded U S A B J D E g e) (q : Guarded U S B A J D' E' g e) :
    records J D E D' E' ⊆ U ∧
    info S ∅ A B ≤ remaining S A B (records J D E D' E') + J.card * (2 * g + 4 * e) := by
  have h₁ := h.guards (empty_subset U) hA hB J D p.guard_sub p.guard_disjoint p.guard_cost
  rw [empty_union] at h₁
  simp only [remaining, sdiff_empty] at h₁
  have h₂ := h.guards p.guards_subset hB hA J D' q.guard_sub q.guard_disjoint q.guard_cost
  rw [remaining_symm S B A, remaining_symm S B A] at h₂
  have hw := union_subset p.guards_subset q.guards_subset
  have hx := union_subset hw (p.cuts_subset hA)
  have h₃ := h.cuts hw hA hB hd J E p.cut_sub
    (fun j hj => (subset_biUnion_of_mem D hj).trans subset_union_left) p.cut_cost
  have h₄ := h.cuts hx hB hA hd.symm J E' q.cut_sub
    (fun j hj => (subset_biUnion_of_mem D' hj).trans
      (subset_union_right.trans subset_union_left)) q.cut_cost
  rw [remaining_symm S B A, remaining_symm S B A] at h₄
  refine ⟨union_subset hx (q.cuts_subset hB), ?_⟩
  unfold records remaining
  unfold remaining at h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

end UniqueCFT.Entropy.Partition
