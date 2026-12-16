module

public import UniqueCFT.Lattice.Mixing.PinnedGap

/-!
# Finite record refinements

A record is represented by the fibers of the map from configurations to
labels. Disjoint spin records combine by a product equivalence. The law
can have arbitrary zeros caused by initial pins.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical

variable {V : Type*}

section Union

variable [DecidableEq V] {A B : Finset V}

/-- Split the patterns of a disjoint union into independent coordinates. -/
def splitPattern (hd : Disjoint A B) :
    (↥(A ∪ B) → Bool) ≃ (↥A → Bool) × (↥B → Bool) where
  toFun u := (fun i => u ⟨i.val, Finset.mem_union_left _ i.property⟩,
    fun i => u ⟨i.val, Finset.mem_union_right _ i.property⟩)
  invFun x i := if hi : i.val ∈ A then x.1 ⟨i.val, hi⟩
    else x.2 ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi⟩
  left_inv u := by
    funext i
    dsimp only
    split <;> rfl
  right_inv x := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      have hi : i.val ∉ A := fun h => Finset.disjoint_left.mp hd h i.property
      simp [hi]

lemma patternEvent_union (hd : Disjoint A B) (u : ↥(A ∪ B) → Bool) :
    patternEvent (A ∪ B) u =
      patternEvent B (splitPattern hd u).2 ∩ patternEvent A (splitPattern hd u).1 := by
  ext σ
  change ((fun i : ↥(A ∪ B) => σ i.val) = u) ↔
    ((fun i : ↥B => σ i.val) = (splitPattern hd u).2 ∧
      (fun i : ↥A => σ i.val) = (splitPattern hd u).1)
  rw [← (splitPattern hd).injective.eq_iff, Prod.mk.injEq, and_comm]
  rfl

lemma sum_pattern_union (hd : Disjoint A B) (f : Set (V → Bool) → ℝ) :
    (∑ u, f (patternEvent (A ∪ B) u)) =
      ∑ x, ∑ y, f (patternEvent B y ∩ patternEvent A x) := by
  have h := Equiv.sum_comp (splitPattern hd)
    (fun p => f (patternEvent B p.2 ∩ patternEvent A p.1))
  rw [Fintype.sum_prod_type] at h
  simpa only [patternEvent_union hd] using h

end Union

variable [Fintype V] {ι : Type*} [Fintype ι]
  (J : V → V → ℝ) (g : V → ℝ) (K : Finset V) (w : ↥K → Bool)

lemma pinnedProb_sum_label (X : (V → Bool) → ι) (E : Set (V → Bool)) :
    (∑ x, pinnedProb J g K w ({σ | X σ = x} ∩ E)) = pinnedProb J g K w E := by
  unfold pinnedProb
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (X σ)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

lemma pinnedProb_label_total (X : (V → Bool) → ι) :
    (∑ x, pinnedProb J g K w {σ | X σ = x}) = 1 := by
  simpa only [Set.inter_univ, pinnedProb_univ] using pinnedProb_sum_label J g K w X Set.univ

lemma pinnedProb_sum_pattern (S : Finset V) (E : Set (V → Bool)) :
    (∑ s, pinnedProb J g K w (patternEvent S s ∩ E)) = pinnedProb J g K w E :=
  pinnedProb_sum_label J g K w (fun σ x => σ (x : ↥S).val) E

lemma pinnedProb_pattern_total (S : Finset V) :
    (∑ s, pinnedProb J g K w (patternEvent S s)) = 1 :=
  pinnedProb_label_total J g K w (fun σ x => σ (x : ↥S).val)

omit [Fintype V] in
lemma patternEvent_empty (u : ↥(∅ : Finset V) → Bool) :
    patternEvent ∅ u = (Set.univ : Set (V → Bool)) := by
  ext σ
  exact iff_true_intro (funext fun i => False.elim (Finset.notMem_empty i.val i.property))

end UniqueCFT.Mixing

end
