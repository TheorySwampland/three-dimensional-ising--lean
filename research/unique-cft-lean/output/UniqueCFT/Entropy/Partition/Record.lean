module

public import UniqueCFT.Entropy.Partition.Measurement
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-! Paying for the guards first and the through-cuts second. A budget
holds after any common pinning. Previously measured sites may therefore
be dropped from either of the sets charged at a particular step. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι κ : Type*} [DecidableEq ι] {S : Finset ι → Finset ι → ℝ}
    {U Z A B : Finset ι} {e : ℝ}

/-- Information bound uniform in the common additional record. -/
structure Budget (U : Finset ι) (S : Finset ι → Finset ι → ℝ)
    (P Q : Finset ι) (e : ℝ) : Prop where
  disjoint : Disjoint P Q
  bound : ∀ Z ⊆ U, info S Z (P \ Z) (Q \ Z) ≤ e

/-- Information between the still unmeasured parts of two fixed wings. -/
def remaining (S : Finset ι → Finset ι → ℝ) (A B Z : Finset ι) : ℝ :=
  info S Z (A \ Z) (B \ Z)

theorem remaining_symm (S : Finset ι → Finset ι → ℝ) (A B Z : Finset ι) :
    remaining S A B Z = remaining S B A Z := info_symm _ _ _ _

/-- Finite telescope with a common upper bound on the cost per record. -/
theorem record_many (F : Finset ι → ℝ) (J : Finset κ) (E : κ → Finset ι)
    (hZ : Z ⊆ U) (hE : ∀ j ∈ J, E j ⊆ U)
    (step : ∀ j ∈ J, ∀ W, Z ⊆ W → W ⊆ U → F W ≤ F (W ∪ E j) + e) :
    F Z ≤ F (Z ∪ J.biUnion E) + J.card * e := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    have hJ : J ⊆ insert j J := subset_insert _ _
    have h₁ := ih (fun k hk => hE k (hJ hk)) (fun k hk => step k (hJ hk))
    have h₂ := step j (mem_insert_self _ _) (Z ∪ J.biUnion E) subset_union_left
      (union_subset hZ (biUnion_subset.mpr fun k hk => hE k (hJ hk)))
    rw [biUnion_insert, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      show Z ∪ (E j ∪ J.biUnion E) = Z ∪ J.biUnion E ∪ E j by ac_rfl]
    linarith only [h₁, h₂]

namespace Law

variable (h : Law U S)
include h

/-- Read exterior guards touching the first wing. Each is separated from
the other wing. No assumption on distances between the guards is needed. -/
theorem guards (hZ : Z ⊆ U) (hA : A ⊆ U) (hB : B ⊆ U)
    (J : Finset κ) (D : κ → Finset ι) (hD : ∀ j ∈ J, D j ⊆ U)
    (hDA : ∀ j ∈ J, Disjoint (D j) A)
    (hc : ∀ j ∈ J, Budget U S (D j) B e) :
    remaining S A B Z ≤ remaining S A B (Z ∪ J.biUnion D) + J.card * e := by
  refine record_many _ _ _ hZ hD ?_
  intro j hj W _ hW
  have hd := hDA j hj
  have hb := (hc j hj).disjoint
  have he : D j \ W ⊆ U \ W := by have := hD j hj; grind
  have ha' : A \ W ⊆ U \ (W ∪ D j \ W) := by grind [Finset.disjoint_left]
  have hb' : B \ W ⊆ U \ (W ∪ D j \ W) := by grind [Finset.disjoint_left]
  have hh := h.exterior hW he ha' hb'
  rw [show W ∪ D j \ W = W ∪ D j by ext; grind] at hh
  unfold remaining
  rw [show A \ (W ∪ D j) = A \ W by ext; grind [Finset.disjoint_left],
    show B \ (W ∪ D j) = B \ W by ext; grind [Finset.disjoint_left]]
  exact hh.trans (add_le_add le_rfl ((hc j hj).bound W hW))

/-- A cut is measured only after the external guards. They are already
absent from the complement charged by purity. -/
theorem cuts {G : κ → Finset ι} (hZ : Z ⊆ U) (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A B)
    (J : Finset κ) (E : κ → Finset ι) (hE : ∀ j ∈ J, E j ⊆ A) (hG : ∀ j ∈ J, G j ⊆ Z)
    (hc : ∀ j ∈ J, Budget U S (E j) (U \ (G j ∪ A)) e) :
    remaining S A B Z ≤ remaining S A B (Z ∪ J.biUnion E) + J.card * (2 * e) := by
  refine record_many _ _ _ hZ (fun j hj => (hE j hj).trans hA) ?_
  intro j hj W hZW hW
  have hjG := hG j hj
  have hjA := hE j hj
  have he : E j \ W ⊆ U \ W := by grind
  have ha' : A \ (W ∪ E j) ⊆ U \ (W ∪ E j \ W) := by grind
  have hb' : B \ (W ∪ E j) ⊆ U \ (W ∪ E j \ W) := by grind
  have hh := h.cut hW he ha' hb' (hd.mono sdiff_subset sdiff_subset)
  rw [show W ∪ E j \ W = W ∪ E j by ext; grind,
    show A \ (W ∪ E j) ∪ E j \ W = A \ W by ext; grind,
    show (U \ (W ∪ E j)) \ (A \ (W ∪ E j)) = (U \ (G j ∪ A)) \ W by ext; grind] at hh
  unfold remaining
  rw [show B \ W = B \ (W ∪ E j) by ext; grind [Finset.disjoint_left]]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((hc j hj).bound W hW) (by norm_num)))

end Law
end UniqueCFT.Entropy.Partition
