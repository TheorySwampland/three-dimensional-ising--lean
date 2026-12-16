module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Tactic.Ring

/-!
# Joint event bounds from separation

Only the comparison of one event against the intersection of the
others is needed. This permits a direct application to the events
in any one class of mutually separated patches.
-/

@[expose] public section
namespace UniqueCFT.Mixing

open scoped Classical

variable {Ω ι : Type*}

/-- A product estimate with a separate comparison factor for each event.
The bound also covers the empty family. -/
theorem joint_le_prod (P : Set Ω → ℝ) (hP : ∀ A, 0 ≤ P A) (h₁ : P Set.univ = 1)
    (I : Finset ι) (A : ι → Set Ω) (C : ι → ℝ) (hC : ∀ i ∈ I, 0 ≤ C i)
    (h : ∀ i ∈ I, ∀ J : Finset ι, J ⊆ I → i ∉ J →
      P (A i ∩ ⋂ j ∈ J, A j) ≤ C i * P (A i) * P (⋂ j ∈ J, A j)) :
    P (⋂ i ∈ I, A i) ≤ (∏ i ∈ I, C i) * ∏ i ∈ I, P (A i) := by
  suffices haux : ∀ J : Finset ι, J ⊆ I →
      P (⋂ j ∈ J, A j) ≤ (∏ j ∈ J, C j) * ∏ j ∈ J, P (A j) from
    haux I (Finset.Subset.refl _)
  intro J
  induction J using Finset.induction_on with
  | empty => simp [h₁]
  | @insert i J hi ih =>
    intro hJ
    have hiI := hJ (Finset.mem_insert_self i J)
    have hJI := Finset.Subset.trans (Finset.subset_insert i J) hJ
    have he : (⋂ j ∈ insert i J, A j) = A i ∩ ⋂ j ∈ J, A j := by
      ext x
      simp
    rw [he, Finset.prod_insert hi, Finset.prod_insert hi]
    refine (h i hiI J hJI hi).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih hJI) (mul_nonneg (hC i hiI) (hP _))).trans_eq ?_
    ring

/-- Uniform comparison on one separation class costs at most one
factor per patch. -/
theorem joint_le_pow (P : Set Ω → ℝ) (hP : ∀ A, 0 ≤ P A) (h₁ : P Set.univ = 1)
    (I : Finset ι) (A : ι → Set Ω) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ I, ∀ J : Finset ι, J ⊆ I → i ∉ J →
      P (A i ∩ ⋂ j ∈ J, A j) ≤ C * P (A i) * P (⋂ j ∈ J, A j)) :
    P (⋂ i ∈ I, A i) ≤ C ^ I.card * ∏ i ∈ I, P (A i) := by
  simpa only [Finset.prod_const] using joint_le_prod P hP h₁ I A (fun _ => C) (fun _ _ => hC) h

/-- The same induction works directly for nonnegative local tests.
This includes conditional expectations of tests against independent
auxiliary variables at each patch. -/
theorem test_prod_le_pow (L : (Ω → ℝ) → ℝ)
    (hL : ∀ F, (∀ x, 0 ≤ F x) → 0 ≤ L F) (h₁ : L (fun _ => 1) = 1)
    (I : Finset ι) (F : ι → Ω → ℝ) (hF : ∀ i ∈ I, ∀ x, 0 ≤ F i x)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ I, ∀ J : Finset ι, J ⊆ I → i ∉ J →
      L (fun x => F i x * ∏ j ∈ J, F j x) ≤ C * L (F i) * L (fun x => ∏ j ∈ J, F j x)) :
    L (fun x => ∏ i ∈ I, F i x) ≤ C ^ I.card * ∏ i ∈ I, L (F i) := by
  suffices haux : ∀ J : Finset ι, J ⊆ I →
      L (fun x => ∏ j ∈ J, F j x) ≤ C ^ J.card * ∏ j ∈ J, L (F j) from
    haux I (Finset.Subset.refl _)
  intro J
  induction J using Finset.induction_on with
  | empty => simp [h₁]
  | @insert i J hi ih =>
    intro hJ
    have hiI := hJ (Finset.mem_insert_self i J)
    have hJI := Finset.Subset.trans (Finset.subset_insert i J) hJ
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    refine (h i hiI J hJI hi).trans ?_
    have h₀ := mul_nonneg hC (hL _ (hF i hiI))
    refine (mul_le_mul_of_nonneg_left (ih hJI) h₀).trans_eq ?_
    ring

end UniqueCFT.Mixing
