module

public import NonzeroQFT.ContactWickMass
import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A union bound over colliding insertion labels for the finite Wick sum. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open scoped Classical

/-- Relabelling all insertion coordinates preserves their collision mass. -/
theorem sum_near_reindex {I J V : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype V] (e : I ≃ J) (near : V → V → Prop)
    (w : (J → V) → ℝ) :
    (∑ z : J → V, if hasNearPair near z then w z else 0) =
      ∑ z : I → V, if hasNearPair near z then w (z ∘ e.symm) else 0 := by
  classical
  let F (z : J → V) := if hasNearPair near z then w z else 0
  have hnear (z : I → V) : hasNearPair near (z ∘ e.symm) ↔ hasNearPair near z := by
    constructor
    · rintro ⟨i, j, hij, h⟩
      exact ⟨e.symm i, e.symm j, e.symm.injective.ne hij, h⟩
    · rintro ⟨i, j, hij, h⟩
      exact ⟨e i, e j, e.injective.ne hij, by simpa using h⟩
  calc
    _ = ∑ z : I → V, F (z ∘ e.symm) := ((Equiv.arrowCongr e (Equiv.refl V)).sum_comp F).symm
    _ = _ := by simp only [F, hnear]

private theorem sum_near_le_sum_pairs {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (near : V → V → Prop) [DecidableRel near] (w : (I → V) → ℝ) (hw : ∀ z, 0 ≤ w z)
    {B : ℝ} (hB : 0 ≤ B)
    (hpairs : ∀ i j : I, i ≠ j →
      (∑ z : I → V, if near (z i) (z j) then w z else 0) ≤ B) :
    (∑ z : I → V, if hasNearPair near z then w z else 0) ≤ (Fintype.card I : ℝ)^2 * B := by
  classical
  let f (i j : I) (z : I → V) := if i ≠ j ∧ near (z i) (z j) then w z else 0
  have hf (i j : I) (z : I → V) : 0 ≤ f i j z := by
    dsimp [f]; split <;> first | exact hw z | exact le_rfl
  calc
    _ ≤ ∑ z : I → V, ∑ i, ∑ j, f i j z := by
      apply Finset.sum_le_sum
      intro z _
      split_ifs with hnear
      · obtain ⟨i, j, hne, h⟩ := hnear
        have heq : f i j z = w z := ite_eq_left ⟨hne, h⟩
        rw [← heq]
        exact (Finset.single_le_sum (fun j _ => hf i j z) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hf i j z)) (Finset.mem_univ i))
      · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hf i j z
    _ = ∑ i, ∑ j, ∑ z : I → V, f i j z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ _i : I, ∑ _j : I, B := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i = j
      · simp [f, h, hB]
      · simpa [f, h] using hpairs i j h
    _ = _ := by simp [pow_two, mul_assoc]

/-- For a label-permutation Wick bound, a compact collision in the full correlation costs
at most the single-collision bound times the number of ordered pairs and permutations.
The estimate uses all labelled Wick terms, including tuples with repeated sites. -/
theorem sum_near_le_of_wick {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (near : V → V → Prop) [DecidableRel near] (w W : (I → V) → ℝ) (hw : ∀ z, 0 ≤ w z)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hW : ∀ z, W z ≤ c * ∑ π : Equiv.Perm I, w (z ∘ π))
    (hpairs : ∀ i j : I, i ≠ j →
      (∑ z : I → V, if near (z i) (z j) then w z else 0) ≤ B) :
    (∑ z : I → V, if hasNearPair near z then W z else 0) ≤
      (c * Fintype.card (Equiv.Perm I) * (Fintype.card I : ℝ)^2) * B := by
  classical
  let F (z : I → V) := if hasNearPair near z then w z else 0
  have hperm (z : I → V) (π : Equiv.Perm I) :
      hasNearPair near (z ∘ π) ↔ hasNearPair near z := by
    constructor
    · rintro ⟨i, j, hij, h⟩
      exact ⟨π i, π j, π.injective.ne hij, h⟩
    · rintro ⟨i, j, hij, h⟩
      exact ⟨π.symm i, π.symm j, π.symm.injective.ne hij, by simpa using h⟩
  have hsum (π : Equiv.Perm I) : (∑ z : I → V, F (z ∘ π)) = ∑ z : I → V, F z :=
    (Equiv.arrowCongr π.symm (Equiv.refl V)).sum_comp F
  have hsingle := sum_near_le_sum_pairs near w hw hB hpairs
  calc
    _ ≤ ∑ z : I → V, c * ∑ π : Equiv.Perm I, F (z ∘ π) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases h : hasNearPair near z
      · simpa [F, hperm, h] using hW z
      · simp [F, hperm, h]
    _ = c * ∑ π : Equiv.Perm I, ∑ z : I → V, F z := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [hsum]
    _ ≤ c * ∑ _π : Equiv.Perm I, (Fintype.card I : ℝ)^2 * B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => hsingle)) hc
    _ = _ := by simp; ring

end NonzeroQFT
end
