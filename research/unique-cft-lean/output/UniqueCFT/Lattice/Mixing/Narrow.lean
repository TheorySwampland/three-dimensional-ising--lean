module

public import UniqueCFT.Lattice.Mixing.Refinement
import Mathlib.Tactic.Ring

/-!
# Narrow-record comparison

A record covered by m patches has first-norm dependence at most
2 √m ε when each patch has cross-ratio bound 1 + ε in arbitrary fields.
The bound is independent of the number of spins or possible report values.
The patches may overlap. Initial pins may meet either observed support.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical

variable {V ι : Type*} [Fintype V] (J : V → V → ℝ) (g : V → ℝ)
  (K : Finset V) (w : ↥K → Bool) (S T : Finset V)
  (I : Finset ι) (P : ι → Finset V) {ε : ℝ}

private lemma recordGap_biUnion (he : 0 ≤ ε)
    (h : ∀ i ∈ I, ∀ f, CrossRatioBound (blockWeight J f (P i) T) (1 + ε))
    {β : Type*} [Fintype β] (Y : (V → Bool) → β) (hY : ∀ y, EventLocal T {σ | Y σ = y}) :
    recordGap (pinnedProb J g K w) (I.biUnion P) Y ≤ I.card * ε ^ 2 := by
  induction I using Finset.induction_on with
  | empty => simp [recordGap_empty]
  | @insert i I hi ih =>
    have hstep := recordGap_step J g K w (I.biUnion P) (P i \ I.biUnion P) (P i) T Y
      Finset.disjoint_sdiff Finset.sdiff_subset hY he (h i (Finset.mem_insert_self _ _))
    rw [Finset.union_sdiff_self_eq_union, Finset.union_comm] at hstep
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    exact hstep.trans (add_le_add_left (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) _)

/-- Joint and product laws of a block pattern and any local report. -/
theorem pinned_pattern_label_l1_of_cover (he : 0 ≤ ε) (hp : ∀ i ∈ I, P i ⊆ S)
    (hcov : ∀ x ∈ S, ∃ i ∈ I, x ∈ P i)
    (h : ∀ i ∈ I, ∀ f, CrossRatioBound (blockWeight J f (P i) T) (1 + ε))
    {β : Type*} [Fintype β] (Y : (V → Bool) → β) (hY : ∀ y, EventLocal T {σ | Y σ = y}) :
    (∑ s, ∑ y, |pinnedProb J g K w (patternEvent S s ∩ {σ | Y σ = y}) -
      pinnedProb J g K w (patternEvent S s) * pinnedProb J g K w {σ | Y σ = y}|) ≤
        2 * Real.sqrt I.card * ε := by
  have hS : I.biUnion P = S := by
    ext x
    rw [Finset.mem_biUnion]
    exact ⟨fun ⟨i, hi, hx⟩ => hp i hi hx, hcov x⟩
  have hg := recordGap_biUnion J g K w T I P he h Y hY
  rw [hS] at hg
  let p := fun u : (↥S → Bool) × β =>
    pinnedProb J g K w (patternEvent S u.1 ∩ {σ | Y σ = u.2})
  let q := fun u : (↥S → Bool) × β =>
    pinnedProb J g K w (patternEvent S u.1) * pinnedProb J g K w {σ | Y σ = u.2}
  have h₁ : ∑ u, p u = 1 := by
    rw [Fintype.sum_prod_type]
    exact pinned_joint_total J g K w S Y
  have h₂ : ∑ u, q u = 1 := by
    rw [Fintype.sum_prod_type]
    exact pinned_product_total J g K w S Y
  have h₃ : (∑ u, Hellinger.gap (p u) (q u)) ≤ I.card * ε ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact hg
  have hl := Hellinger.l1_of_gap p q (fun _ => pinnedProb_nonneg _ _ _ _ _)
    (fun _ => mul_nonneg (pinnedProb_nonneg _ _ _ _ _) (pinnedProb_nonneg _ _ _ _ _))
    h₁ h₂ I.card he h₃
  rw [Fintype.sum_prod_type] at hl
  exact hl

theorem pinned_l1_of_cover (he : 0 ≤ ε) (hp : ∀ i ∈ I, P i ⊆ S)
    (hcov : ∀ x ∈ S, ∃ i ∈ I, x ∈ P i)
    (h : ∀ i ∈ I, ∀ f, CrossRatioBound (blockWeight J f (P i) T) (1 + ε)) :
    (∑ s, ∑ t, |pinnedProb J g K w (patternEvent S s ∩ patternEvent T t) -
      pinnedProb J g K w (patternEvent S s) * pinnedProb J g K w (patternEvent T t)|) ≤
        2 * Real.sqrt I.card * ε :=
  pinned_pattern_label_l1_of_cover J g K w S T I P he hp hcov h
    (fun σ i => σ (i : ↥T).val) (patternEvent_local T)

section Coarsening

variable {α β : Type*} [Fintype α] [Fintype β]
  (X : (V → Bool) → α) (Y : (V → Bool) → β)
  (hX : ∀ x, EventLocal S {σ | X σ = x})

omit [Fintype α] in
include hX in
private lemma pinnedProb_coarsen (x : α) (E : Set (V → Bool)) :
    pinnedProb J g K w ({σ | X σ = x} ∩ E) =
      ∑ s, if X (extendSpin S s) = x then pinnedProb J g K w (patternEvent S s ∩ E) else 0 := by
  rw [← pinnedProb_sum_pattern J g K w S ({σ | X σ = x} ∩ E)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hf (σ : V → Bool) (hσ : σ ∈ patternEvent S s) :
      σ ∈ {τ | X τ = x} ↔ X (extendSpin S s) = x := by
    apply hX x
    intro v hv
    have he : (fun i : ↥S => σ i.val) = s := hσ
    simpa [extendSpin, hv] using congrFun he ⟨v, hv⟩
  split
  · next h =>
    apply congrArg (pinnedProb J g K w)
    ext σ
    exact ⟨fun hh => ⟨hh.1, hh.2.2⟩, fun hh => ⟨hh.1, (hf σ hh.1).mpr h, hh.2⟩⟩
  · next h =>
    have hempty : patternEvent S s ∩ ({σ | X σ = x} ∩ E) = ∅ := by
      ext σ
      exact iff_false_intro (fun hh => h ((hf σ hh.1).mp hh.2.1))
    rw [hempty]
    simp [pinnedProb]

omit [Fintype β] in
include hX in
private lemma pinned_label_contraction (y : β) :
    (∑ x, |pinnedProb J g K w ({σ | X σ = x} ∩ {σ | Y σ = y}) -
      pinnedProb J g K w {σ | X σ = x} * pinnedProb J g K w {σ | Y σ = y}|) ≤
    ∑ s, |pinnedProb J g K w (patternEvent S s ∩ {σ | Y σ = y}) -
      pinnedProb J g K w (patternEvent S s) * pinnedProb J g K w {σ | Y σ = y}| := by
  have hz (x : α) := pinnedProb_coarsen J g K w S X hX x Set.univ
  simp only [Set.inter_univ] at hz
  simp_rw [pinnedProb_coarsen J g K w S X hX _ {σ | Y σ = y}, hz,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_eq_single (X (extendSpin S s))]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

end Coarsening

/-- Pinned total variation with no dependence on the cardinality of the label spaces. -/
theorem pinned_label_l1_of_cover (he : 0 ≤ ε) (hp : ∀ i ∈ I, P i ⊆ S)
    (hcov : ∀ x ∈ S, ∃ i ∈ I, x ∈ P i)
    (h : ∀ i ∈ I, ∀ f, CrossRatioBound (blockWeight J f (P i) T) (1 + ε))
    {α β : Type*} [Fintype α] [Fintype β] (X : (V → Bool) → α) (Y : (V → Bool) → β)
    (hX : ∀ x, EventLocal S {σ | X σ = x}) (hY : ∀ y, EventLocal T {σ | Y σ = y}) :
    (∑ x, ∑ y, |pinnedProb J g K w ({σ | X σ = x} ∩ {σ | Y σ = y}) -
      pinnedProb J g K w {σ | X σ = x} * pinnedProb J g K w {σ | Y σ = y}|) ≤
        2 * Real.sqrt I.card * ε := by
  rw [Finset.sum_comm]
  have hh := pinned_pattern_label_l1_of_cover J g K w S T I P he hp hcov h Y hY
  rw [Finset.sum_comm] at hh
  exact (Finset.sum_le_sum fun y _ => pinned_label_contraction J g K w S X Y hX y).trans hh

end UniqueCFT.Mixing

end
