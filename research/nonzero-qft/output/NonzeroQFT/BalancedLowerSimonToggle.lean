module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SymmDiff

/-! Finite edge-set identities for switching a chain and removing its crossing edge. -/

@[expose] public section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

open scoped symmDiff

variable {E : Type*} [DecidableEq E]

theorem symmDiff_subset_of_subsets {A P D : Finset E} (hA : A ⊆ D) (hP : P ⊆ D) :
    A ∆ P ⊆ D :=
  Finset.symmDiff_subset_union.trans (Finset.union_subset hA hP)

/-- Restoring the crossing edge to the switched symmetric difference recovers the
original active edge set. -/
theorem insert_symmDiff_erase_toggle {A B P : Finset E} {e : E}
    (heA : e ∈ A) (heB : e ∉ B) (heP : e ∉ P) :
    insert e ((A ∆ P).erase e ∆ (B ∆ P)) = A ∆ B := by
  calc
    insert e ((A ∆ P).erase e ∆ (B ∆ P)) = (A ∆ P) ∆ (B ∆ P) := by
      ext x
      by_cases hx : x = e
      · subst x
        simp [Finset.mem_symmDiff, heA, heB, heP]
      · simp [Finset.mem_symmDiff, hx]
    _ = A ∆ B := by simp [symmDiff_symmDiff_symmDiff_comm]

/-- Switching edges in the symmetric difference preserves the total cardinality.
Removing the crossing edge then reduces the total by one. -/
theorem card_erase_toggle_add_card_toggle {A B P : Finset E} {e : E}
    (hP : P ⊆ A ∆ B) (heA : e ∈ A) (heP : e ∉ P) :
    A.card + B.card = ((A ∆ P).erase e).card + (B ∆ P).card + 1 := by
  have hmem (x : E) :
      (x ∈ (A ∆ P) ∪ (B ∆ P) ↔ x ∈ A ∪ B) ∧
      (x ∈ (A ∆ P) ∩ (B ∆ P) ↔ x ∈ A ∩ B) := by
    by_cases hx : x ∈ P
    · rcases Finset.mem_symmDiff.mp (hP hx) with ⟨hA, hB⟩ | ⟨hB, hA⟩ <;>
        simp [Finset.mem_symmDiff, hx, hA, hB]
    · simp [Finset.mem_symmDiff, hx]
  have hUnion : (A ∆ P) ∪ (B ∆ P) = A ∪ B := Finset.ext fun x => (hmem x).1
  have hInter : (A ∆ P) ∩ (B ∆ P) = A ∩ B := Finset.ext fun x => (hmem x).2
  have he : e ∈ A ∆ P := Finset.mem_symmDiff.mpr (Or.inl ⟨heA, heP⟩)
  calc
    A.card + B.card = (A ∪ B).card + (A ∩ B).card :=
      (Finset.card_union_add_card_inter A B).symm
    _ = ((A ∆ P) ∪ (B ∆ P)).card + ((A ∆ P) ∩ (B ∆ P)).card := by rw [hUnion, hInter]
    _ = (A ∆ P).card + (B ∆ P).card := Finset.card_union_add_card_inter _ _
    _ = ((A ∆ P).erase e).card + (B ∆ P).card + 1 := by
      rw [← Finset.card_erase_add_one he, Nat.add_right_comm]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
