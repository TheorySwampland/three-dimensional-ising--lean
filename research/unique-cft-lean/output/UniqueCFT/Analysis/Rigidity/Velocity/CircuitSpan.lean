module

public import UniqueCFT.Analysis.Rigidity.Velocity.Circuit
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Distance along the ordered path. Moving the reference position
only costs the length of the intervening edges times the net charge.
An interval is always shrunk to two occupied positions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n a b s t k : ℕ} {d : ℕ → ℝ} {z : ι → ℕ} {w : ι → ℝ}

structure Span (z : ι → ℕ) (w : ι → ℝ) (a b : ℕ) : Prop where
  cover : ∀ i, w i ≠ 0 → a ≤ z i ∧ z i ≤ b
  left : ∃ i, w i ≠ 0 ∧ z i = a
  right : ∃ i, w i ≠ 0 ∧ z i = b

omit [Fintype ι] in
theorem Span.le (h : Span z w a b) : a ≤ b := by
  obtain ⟨i,hi,he⟩ := h.left
  exact he ▸ (h.cover i hi).2

def span (d : ℕ → ℝ) (a b : ℕ) := ∑ k ∈ Ico a b, d k

def fund (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (a b : ℕ) :=
  move d n z v w b + span d a b * ‖net v w‖

theorem span_nonneg (hd : ∀ k < n, 0 ≤ d k) (hb : b ≤ n) (a : ℕ) :
    0 ≤ span d a b :=
  sum_nonneg fun _ hk => hd _ (lt_of_lt_of_le (mem_Ico.mp hk).2 hb)

theorem span_add (d : ℕ → ℝ) (hs : a ≤ s) (hb : s ≤ b) :
    span d a s + span d s b = span d a b := by
  unfold span
  rw [sum_Ico_eq_sub _ hs,sum_Ico_eq_sub _ hb,sum_Ico_eq_sub _ (hs.trans hb)]
  ring

theorem span_mono (hd : ∀ k < n, 0 ≤ d k) (hb : b ≤ n) (hs : a ≤ s) (ht : t ≤ b) :
    span d s t ≤ span d a b :=
  sum_le_sum_of_subset_of_nonneg (fun _ hk =>
    mem_Ico.mpr ⟨hs.trans (mem_Ico.mp hk).1,(mem_Ico.mp hk).2.trans_le ht⟩)
    (fun k hk _ => hd k ((mem_Ico.mp hk).2.trans_le hb))

theorem flow_before (h : Span z w a b) (hk : k < a) (v : ι → E) :
    flow z v w k = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  rw [ite_eq_right (not_le.mpr (hk.trans_le (h.cover i hi).1))]

theorem flow_after (h : Span z w a b) (hk : b ≤ k) (v : ι → E) :
    flow z v w k = net v w := by
  unfold flow net
  apply sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  rw [ite_eq_left ((h.cover i hi).2.trans hk)]

theorem move_single (h : ∀ i, w i ≠ 0 → z i = a) (d : ℕ → ℝ) (n : ℕ) (v : ι → E) :
    move d n z v w a = 0 := by
  apply sum_eq_zero
  intro k _
  have he : flow z v w k = if a ≤ k then net v w else 0 := by
    unfold flow net
    split
    next hk =>
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : w i = 0
      · simp [hi]
      rw [h i hi,ite_eq_left hk]
    next hk =>
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : w i = 0
      · simp [hi]
      rw [h i hi,ite_eq_right hk]
  rw [he,sub_self,norm_zero,mul_zero]

theorem fund_nonneg (hd : ∀ k < n, 0 ≤ d k) (hb : b ≤ n)
    (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (a : ℕ) : 0 ≤ fund d n z v w a b :=
  add_nonneg (sum_nonneg fun k hk => mul_nonneg (hd k (mem_range.mp hk)) (norm_nonneg _))
    (mul_nonneg (span_nonneg hd hb a) (norm_nonneg _))

theorem move_change (hd : ∀ k < n, 0 ≤ d k) (hb : b ≤ n)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) :
    move d n z v w s ≤ move d n z v w t + span d a b * ‖net v w‖ := by
  have he : (range n).filter (fun k => k ∈ Ico a b) = Ico a b := by
    ext k
    simp only [mem_filter,mem_Ico,mem_range]
    omega
  rw [move,move,span,sum_mul,←he,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro k hk
  by_cases hi : k ∈ Ico a b
  · rw [ite_eq_left hi,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (hd k (mem_range.mp hk))
    by_cases h₁ : s ≤ k <;> by_cases h₂ : t ≤ k
    · rw [ite_eq_left h₁,ite_eq_left h₂]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [ite_eq_left h₁,ite_eq_right h₂,sub_zero]
      exact norm_sub_le _ _
    · rw [ite_eq_right h₁,ite_eq_left h₂,sub_zero]
      exact norm_le_norm_sub_add _ _
    rw [ite_eq_right h₁,ite_eq_right h₂]
    exact le_add_of_nonneg_right (norm_nonneg _)
  rw [ite_eq_right hi,add_zero]
  rw [mem_Icc] at hs ht
  rw [mem_Ico] at hi
  by_cases h₁ : s ≤ k
  · rw [ite_eq_left h₁,ite_eq_left (by omega : t ≤ k)]
  rw [ite_eq_right h₁,ite_eq_right (by omega : ¬ t ≤ k)]

end UniqueCFT.Rigidity.Velocity.Circuit
end
