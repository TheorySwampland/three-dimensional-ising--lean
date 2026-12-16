module

public import UniqueCFT.Entropy.Partition.Block
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! A finite upper partition theorem independent of the lattice geometry.
Its hypotheses are four families of separated information budgets. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

open Finset

variable {ι κ : Type*} [DecidableEq ι]

/-- Unmeasured blocks a and b and their enlarged comparison regions P
and Q. Distant records lie outside both comparison regions. -/
structure Blocks (U : Finset ι) (S : Finset ι → Finset ι → ℝ) (A B Z : Finset ι)
    (n : ℕ) (a b P Q : ℕ → Finset ι) (e f : ℝ) : Prop where
  cover_left : prior a n = A \ Z
  cover_right : prior b n = B \ Z
  left : ∀ i < n, a i ⊆ P i
  right : ∀ i < n, b i ⊆ Q i
  disjoint : ∀ i < n, Disjoint (P i) (Q i)
  previous : ∀ i < n, Budget U S (a i ∪ b i) (prior a i ∪ prior b i) e
  far : ∀ i < n, Budget U S (a i ∪ b i) (Z \ (P i ∪ Q i)) f

variable {U A B Z : Finset ι} {S : Finset ι → Finset ι → ℝ}
    {J : Finset κ} {D E D' E' : κ → Finset ι}
    {n : ℕ} {a b P Q : ℕ → Finset ι} {g c e f : ℝ}

theorem Law.compare_blocks (h : Law U S) (hZ : Z ⊆ U) (hA : A ⊆ U) (hB : B ⊆ U)
    (p : Blocks U S A B Z n a b P Q e f) :
    remaining S A B Z ≤ ∑ i ∈ range n, info S ∅ (P i) (Q i) + n * (e + f) := by
  have ha (i : ℕ) (hi : i < n) : a i ⊆ U \ Z := by
    have hs : a i ⊆ prior a n := subset_biUnion_of_mem a (mem_range.mpr hi)
    rw [p.cover_left] at hs
    grind
  have hb (i : ℕ) (hi : i < n) : b i ⊆ U \ Z := by
    have hs : b i ⊆ prior b n := subset_biUnion_of_mem b (mem_range.mpr hi)
    rw [p.cover_right] at hs
    grind
  have ht := h.split_many hZ ha hb p.previous
  rw [p.cover_left, p.cover_right] at ht
  have hl : ∑ i ∈ range n, info S Z (a i) (b i) ≤
      ∑ i ∈ range n, (info S ∅ (P i) (Q i) + f) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact h.localize hZ (ha i hi') (hb i hi') (p.left i hi') (p.right i hi')
      (p.disjoint i hi') (p.far i hi')
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hl
  unfold remaining
  linarith only [ht, hl]

/-- Upper bound with the costs of external guards, cuts, previous blocks,
and distant records kept separate. -/
theorem Law.partition (h : Law U S) (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A B)
    (p : Guarded U S A B J D E g c) (q : Guarded U S B A J D' E' g c)
    (r : Blocks U S A B (records J D E D' E') n a b P Q e f) :
    info S ∅ A B ≤ ∑ i ∈ range n, info S ∅ (P i) (Q i) +
      (J.card * (2 * g + 4 * c) + n * (e + f)) := by
  obtain ⟨hz, h₁⟩ := h.read_both hA hB hd p q
  linarith only [h₁, h.compare_blocks hz hA hB r]

end UniqueCFT.Entropy.Partition
