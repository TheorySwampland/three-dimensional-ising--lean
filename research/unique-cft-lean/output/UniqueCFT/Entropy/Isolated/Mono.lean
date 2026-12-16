module

public import UniqueCFT.Entropy.Isolated.Block
public import UniqueCFT.Entropy.Isolated.Merge
import Mathlib.Tactic.Linarith

/-! The single-color deletion inequality for an arbitrary finite
sequence of tube merges. It bounds the sum of the exterior readings
after every earlier mark has been restored exactly once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {T A F : ℕ → VonNeumannAlgebra H} {B : ℝ}

/-- T n is the tube of the first n cells, A n is cell n, and F n
is the finite matrix mark inside it. No data at T 0 are used. -/
structure Merges (Ω : H) (T A F : ℕ → VonNeumannAlgebra H) (B : ℝ) : Prop where
  first : T 1 = A 0
  nonneg : 0 ≤ B
  factor : ∀ j, Factor (F j)
  split : ∀ n, 0 < n → ∃ D L R : VonNeumannAlgebra H,
    T n = join D L ∧ A n = join D R ∧ T (n+1) = join (join D R) L ∧
    (∀ j < n, F j ≤ L) ∧ F n ≤ R ∧ Apart D L ∧ Apart D R ∧ Apart L R ∧
    (spatialGain Ω).test R ∧ chargeAt Ω D (join D L) R ≤ ENNReal.ofReal B

namespace Merges

variable (h : Merges Ω T A F B)
include h

theorem apart (i j : ℕ) (hij : i < j) : Apart (F i) (F j) := by
  obtain ⟨_,_,_,_,_,_,hi,hj,_,_,ha,_⟩ := h.split j (Nat.zero_lt_of_lt hij)
  exact ha.mono (hi _ hij) hj

theorem merge (v : Vacuum Ω) (n : ℕ) :
    (mutualInfo Ω (block F n) (T (n+1)).commutant -
      mutualInfo Ω (block F n) (T (n+2)).commutant) +
    (mutualInfo Ω (F (n+1)) (A (n+1)).commutant -
      mutualInfo Ω (F (n+1)) (history (T (n+2)).commutant F (n+1))) ≤ B := by
  obtain ⟨D,L,R,he,ht,hi,hl,hr,hd,hd',ha,hx,hc⟩ := h.split (n+1) (Nat.succ_pos _)
  have hb : block F n ≤ L := block_le.mpr fun _ hj => hl _ (Nat.lt_succ_of_le hj)
  rw [history_block, he,ht,hi]
  exact delete_merge_real v (block_factor v h.factor h.apart n) hb (h.factor _) hr
    hd hd' ha hx h.nonneg hc

theorem finite_delete (v : Vacuum Ω) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (mutualInfo Ω (F j) (A j).commutant -
      mutualInfo Ω (F j) (history (T (n+1)).commutant F j))) ≤ (n : ℝ)*B := by
  induction n with
  | zero => simp [h.first]
  | succ n ih =>
    obtain ⟨D,L,R,he,_,hi,hl,_⟩ := h.split (n+1) (Nat.succ_pos _)
    have hb : block F n ≤ L := block_le.mpr fun _ hj => hl _ (Nat.lt_succ_of_le hj)
    have h₁ : Apart (T (n+1)).commutant (block F n) := by
      rw [he]; exact anti (hb.trans (le_join_right _ _))
    have h₂ : Apart (T (n+2)).commutant (block F n) := by
      rw [hi]; exact anti (hb.trans (le_join_right _ _))
    have hx := block_difference v h.factor h.apart h₁ h₂
    rw [Finset.sum_range_succ,Nat.cast_succ, Finset.sum_sub_distrib]
    rw [Finset.sum_sub_distrib] at ih hx
    linarith only [ih,hx,h.merge v n]

theorem mono (v : Vacuum Ω) (n : ℕ) :
    (∑ j ∈ Finset.range n, (mutualInfo Ω (F j) (A j).commutant -
      mutualInfo Ω (F j) (history (T n).commutant F j))) ≤ (n : ℝ)*B := by
  cases n with
  | zero => simp
  | succ n =>
    exact (h.finite_delete v n).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) h.nonneg)

end Merges
end UniqueCFT.Entropy.Isolated
end
