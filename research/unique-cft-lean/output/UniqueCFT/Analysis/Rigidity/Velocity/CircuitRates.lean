module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPrefix
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summation by parts over the distinct chord lengths of one packet.
All proper prefixes are nonnegative. The signed sum itself is retained
with the smallest value of the decreasing rate envelope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set
open scoped Classical

variable {ι : Type*} {S : Finset ι} {A d r : ι → ℝ} {ε C : ℝ}

private theorem weighted (A r : ι → ℝ) (S : Finset ι) (m : ℝ)
    (hm : ∀ i ∈ S, m ≤ r i) (he : ∃ i ∈ S, r i = m)
    (hh : ∀ t ≥ m, 0 ≤ ∑ i ∈ S.filter (fun i => t < r i), A i) :
    m * ∑ i ∈ S, A i ≤ ∑ i ∈ S, r i*A i := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    let T := S.filter fun i => m < r i
    have hs : T ⊂ S := by
      refine ⟨filter_subset _ _,fun h => ?_⟩
      obtain ⟨i,hi,hr⟩ := he
      exact ((mem_filter.mp (h hi)).2).ne hr.symm
    have hu : (∑ i ∈ S, r i*A i)-m*(∑ i ∈ S, A i) =
        (∑ i ∈ T, r i*A i)-m*(∑ i ∈ T, A i) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
      symm
      refine sum_subset hs.1 ?_
      intro i hi ht
      have hmi := (hm i hi).eq_of_not_lt (fun hl => ht (mem_filter.mpr ⟨hi,hl⟩))
      rw [hmi,sub_self]
    rw [← sub_nonneg,hu]
    rcases T.eq_empty_or_nonempty with ht|ht
    · simp [ht]
    obtain ⟨j,hj,hr⟩ := exists_min_image T r ht
    have hl := (mem_filter.mp hj).2.le
    have hb (t : ℝ) (h : r j ≤ t) : 0 ≤ ∑ i ∈ T.filter (fun i => t < r i), A i := by
      have he' : T.filter (fun i => t < r i) = S.filter (fun i => t < r i) := by
        ext i
        simp only [T,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h' => ⟨⟨h'.1,(hl.trans h).trans_lt h'.2⟩,h'.2⟩⟩
      rw [he']
      exact hh _ (hl.trans h)
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hl (hh _ le_rfl)).trans
      (ih T hs (r j) hr ⟨j,hj,rfl⟩ hb))

private theorem lower_sum (hs : S.Nonempty)
    (hr : ∀ i ∈ S, ∀ j ∈ S, d i ≤ d j → r j ≤ r i)
    (hA : ∀ t : ℝ, (∃ i ∈ S, t < d i) →
      0 ≤ ∑ i ∈ S.filter (fun i => d i ≤ t), A i) :
    ∃ i ∈ S, r i * ∑ j ∈ S, A j ≤ ∑ j ∈ S, r j*A j := by
  obtain ⟨i,hi,hm⟩ := exists_min_image S r hs
  refine ⟨i,hi,weighted A r S _ hm ⟨i,hi,rfl⟩ ?_⟩
  intro t ht
  let T := S.filter fun j => t < r j
  rcases T.eq_empty_or_nonempty with he|he
  · change 0 ≤ ∑ j ∈ T, A j
    simp [he]
  obtain ⟨j,hj,hmax⟩ := exists_max_image T d he
  obtain ⟨hjS,hjt⟩ := mem_filter.mp hj
  have hd : d j < d i := lt_of_not_ge fun h => hjt.not_ge ((hr i hi j hjS h).trans ht)
  have he' : S.filter (fun j => t < r j) = S.filter (fun k => d k ≤ d j) := by
    ext k
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,hmax _ (mem_filter.mpr h)⟩,fun h =>
      ⟨h.1,hjt.trans_le (hr k h.1 j hjS h.2)⟩⟩
  rw [he']
  exact hA _ ⟨i,hi,hd⟩

theorem prefix_rates (hC : 1 ≤ C) (_hε : 0 ≤ ε)
    (hA : ∀ t : ℝ, (∃ i ∈ S, t < d i) →
      0 ≤ ∑ i ∈ S.filter (fun i => d i ≤ t), A i)
    (hz : ∀ i ∈ S, ¬ 0 < d i → A i = 0)
    (hb : ∀ i ∈ S, r i ∈ Icc (1:ℝ) C)
    (hr : ∀ i ∈ S, ∀ j ∈ S, 0 < d i → d i ≤ d j → r j ≤ r i+ε) :
    ∃ m ∈ Icc (1:ℝ) C, m * (∑ i ∈ S, A i) ≤
      (∑ i ∈ S, r i*A i) + ε * ∑ i ∈ S, |A i| := by
  rcases S.eq_empty_or_nonempty with hs|hs
  · exact ⟨1,⟨le_rfl,hC⟩,by simp [hs]⟩
  have ht (i : ι) (hi : i ∈ S) : ∃ j ∈ S, d i ≤ d j ∧
      ∀ k ∈ S, d i ≤ d k → r k ≤ r j := by
    obtain ⟨j,hj,hmax⟩ := exists_max_image (S.filter (fun k => d i ≤ d k)) r
      ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩
    exact ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,fun k hk hd =>
      hmax _ (mem_filter.mpr ⟨hk,hd⟩)⟩
  have : Nonempty ι := ⟨hs.choose⟩
  choose! j h₁ h₂ h₃ using ht
  let R i := r (j i)
  have ha (i : ι) (hi : i ∈ S) (k : ι) (hk : k ∈ S) (hd : d i ≤ d k) : R k ≤ R i :=
    h₃ i hi _ (h₁ k hk) (hd.trans (h₂ k hk))
  obtain ⟨i,hi,he⟩ := lower_sum hs ha hA
  refine ⟨R i,hb _ (h₁ i hi),he.trans ?_⟩
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  by_cases hd : 0 < d k
  · have hl : 0 ≤ R k-r k := sub_nonneg.mpr (h₃ k hk k hk le_rfl)
    have hu : R k-r k ≤ ε := sub_le_iff_le_add'.mpr (hr k hk _ (h₁ k hk) hd (h₂ k hk))
    have hh := mul_le_mul_of_nonneg_left (le_abs_self (A k)) hl
    linarith only [hh,mul_le_mul_of_nonneg_right hu (abs_nonneg (A k))]
  simp [hz k hk hd]

end UniqueCFT.Rigidity.Velocity.Circuit
end
