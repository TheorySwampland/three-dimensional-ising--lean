module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSpan
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Choose a cut at a cheap edge of every full window of length R.
A single long edge cuts itself. Each charged window is disjoint
from the windows already used. The uncharged tail has length at
most twice R and is kept at the beginning of the next segment. -/

@[expose] public section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {n a b : ℕ} {d w : ℕ → ℝ} {R : ℝ}

private theorem window (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, 0 ≤ w i)
    (hR : 0 < R) (hb : b < n) (hp : R < span d b (n-1)) :
    ∃ c k, b < c ∧ c ≤ k ∧ k < n ∧ span d b (c-1) ≤ R ∧
      span d c k ≤ 2*R ∧ R*w (c-1) ≤ span (fun i => d i*w i) b k := by
  let T := (Ico b n).filter (fun k => R < span d b k)
  have ht : T.Nonempty := ⟨n-1,mem_filter.mpr ⟨mem_Ico.mpr (by omega),hp⟩⟩
  let k := T.min' ht
  have hk : k ∈ T := min'_mem _ _
  obtain ⟨hk',hs⟩ := mem_filter.mp hk
  obtain ⟨hb',hn⟩ := mem_Ico.mp hk'
  have ha : b < k := hb'.lt_of_ne fun he => by
    rw [he,span,Ico_self,sum_empty] at hs
    exact hs.not_ge hR.le
  have hs' : span d b (k-1) ≤ R := by
    by_contra! hh
    have hm : k ≤ k-1 := min'_le T (k-1) (mem_filter.mpr ⟨mem_Ico.mpr (by omega),hh⟩)
    omega
  by_cases he : R ≤ d (k-1)
  · refine ⟨k,k,ha,le_rfl,hn,hs',?_,?_⟩
    · simpa only [span,Ico_self,sum_empty] using (show (0:ℝ) ≤ 2*R by linarith)
    refine (mul_le_mul_of_nonneg_right he (hw _)).trans ?_
    exact single_le_sum (f := fun i => d i*w i) (fun i _ => mul_nonneg (hd i) (hw i))
      (mem_Ico.mpr (by omega))
  obtain ⟨i,hi,hm⟩ := exists_min_image (Ico b k) w ⟨b,mem_Ico.mpr ⟨le_rfl,ha⟩⟩
  obtain ⟨hbi,hik⟩ := mem_Ico.mp hi
  have hf : span d b k = span d b (k-1) + d (k-1) := by
    rw [← span_add d (show b ≤ k-1 by omega) (show k-1 ≤ k by omega)]
    have hs'' : Ico (k-1) k = {k-1} := by ext; simp only [mem_Ico,mem_singleton]; omega
    simp only [span,hs'',sum_singleton]
  refine ⟨i+1,k,by omega,hik,hn,?_,?_,?_⟩
  · exact (span_mono (fun j _ => hd j) (le_refl _) (le_refl b) (by omega)).trans hs'
  · refine (span_mono (fun j _ => hd j) hn.le (by omega : b ≤ i+1) (le_refl k)).trans ?_
    linarith only [hf,he,hs']
  rw [Nat.add_sub_cancel]
  refine (mul_le_mul_of_nonneg_right hs.le (hw i)).trans ?_
  rw [span,sum_mul]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hm j hj) (hd j)

theorem windows_from (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, 0 ≤ w i)
    (hR : 0 < R) (ha : a ≤ b) (hb : b < n) (hp : span d a b ≤ 2*R) :
    ∃ (m : ℕ) (t : ℕ → ℕ), StrictMono t ∧ t 0 = a ∧ t (m+1) = n ∧
      (∀ j ≤ m, span d (t j) (t (j+1)-1) ≤ 3*R) ∧
      R*(∑ j ∈ range m, w (t (j+1)-1)) ≤ span (fun i => d i*w i) b n := by
  induction e : n-b using Nat.strong_induction_on generalizing a b with
  | ind N ih =>
    by_cases he : span d b (n-1) ≤ R
    · let t : ℕ → ℕ := fun j => if j = 0 then a else n+j-1
      refine ⟨0,t,strictMono_nat_of_lt_succ ?_,by simp [t],by simp [t],?_,?_⟩
      · intro j
        have ht (i : ℕ) : t (i+1) = n+i := by simp [t,←Nat.add_assoc]
        cases j with
        | zero => rw [ht,show t 0 = a by simp [t],Nat.add_zero]; exact ha.trans_lt hb
        | succ j => rw [ht,ht]; exact Nat.add_lt_add_left (Nat.lt_succ_self _) _
      · intro j hj
        rw [Nat.eq_zero_of_le_zero hj]
        simp only [t,ite_eq_left rfl,zero_add,ite_eq_right one_ne_zero,Nat.add_sub_cancel]
        rw [←span_add d ha (by omega : b ≤ n-1)]
        linarith only [he,hp]
      rw [sum_range_zero,mul_zero]
      exact span_nonneg (fun i _ => mul_nonneg (hd i) (hw i)) (le_refl n) _
    obtain ⟨c,k,hc,hk,hn,h₁,h₂,h₃⟩ := window hd hw hR hb (lt_of_not_ge he)
    obtain ⟨m,t,ht,ht₀,htn,h₄,h₅⟩ := ih (n-k) (by omega) hk hn h₂ rfl
    let u : ℕ → ℕ := fun j => if j = 0 then a else t (j-1)
    have hu (j : ℕ) : u (j+1) = t j := by simp [u]
    have hu₀ : u 0 = a := by simp [u]
    refine ⟨m+1,u,strictMono_nat_of_lt_succ ?_,hu₀,(hu _).trans htn,?_,?_⟩
    · intro j
      cases j with
      | zero => rw [hu,hu₀,ht₀]; exact ha.trans_lt hc
      | succ j => rw [hu,hu]; exact ht (Nat.lt_succ_self _)
    · intro j hj
      cases j with
      | zero =>
        rw [hu,hu₀,ht₀,← span_add d ha (by omega : b ≤ c-1)]
        linarith only [hp,h₁]
      | succ j =>
        rw [hu,hu]
        exact h₄ j (Nat.le_of_succ_le_succ hj)
    rw [sum_range_succ',hu,ht₀,mul_add,←span_add _ (hc.le.trans hk) hn.le]
    simp only [hu]
    rw [add_comm]
    exact add_le_add h₃ h₅

theorem windows (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, 0 ≤ w i)
    (hR : 0 < R) (hn : 0 < n) :
    ∃ (m : ℕ) (t : ℕ → ℕ), StrictMono t ∧ t 0 = 0 ∧ t (m+1) = n ∧
      (∀ j ≤ m, span d (t j) (t (j+1)-1) ≤ 3*R) ∧
      R*(∑ j ∈ range m, w (t (j+1)-1)) ≤ ∑ i ∈ range n, d i*w i := by
  simpa only [span,Nat.Ico_zero_eq_range] using
    windows_from hd hw hR (le_refl 0) hn (by simp [span]; linarith)

end UniqueCFT.Rigidity.Velocity.Circuit
end
