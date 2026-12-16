module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPacket
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCombine
import Mathlib.Tactic.Linarith

/-! Ordered scalar transport splits into pairs with no cancellation
at any cut. This exact equality permits synchronization of several
scalar transports along selected atoms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {v u : ι → ℝ}

private theorem pair_cut (z : ι → ℕ) {i j : ι}
    (hs : ∀ t, u t ≠ 0 → t = i ∨ t = j) (hn : net v u = 0) (k : ℕ) :
    |flow z v u k| =
      if (z i ≤ k ∧ k < z j) ∨ (z j ≤ k ∧ k < z i) then |u j * v j| else 0 := by
  have he : flow z v u k =
      ∑ t, ((if z t ≤ k then u t * v t else 0) - (if z i ≤ k then u t * v t else 0)) := by
    rw [sum_sub_distrib]
    by_cases h : z i ≤ k <;> simp only [h,↓reduceIte,net,flow,smul_eq_mul,sum_const_zero,
      sub_zero] at hn ⊢
    rw [hn,sub_zero]
  rw [he,sum_eq_single j]
  · by_cases hi : z i ≤ k <;> by_cases hj : z j ≤ k <;> simp [hi,hj,←not_le]
  · intro t _ ht
    by_cases h : u t = 0
    · simp [h]
    rw [(hs _ h).resolve_right ht,sub_self]
  exact fun h => (h (mem_univ j)).elim

theorem axis_pairs (z : ι → ℕ) (h : net v 1 = 0) :
    ∃ u : ι ⊕ ι × ι → ι → ℝ, (∀ s i, 0 ≤ u s i) ∧ (∀ i, ∑ s, u s i = 1) ∧
      (∀ s, size (u s) ≤ 2) ∧ (∀ s, net v (u s) = 0) ∧
      ∀ k, ∑ s, |flow z v (u s) k| ≤ |flow z v 1 k| := by
  obtain ⟨M,hM,hr,hc,hcut⟩ := matching z (f := v) (by
    simpa only [net,Pi.one_apply,one_smul] using h)
  obtain ⟨u,hu,hs,hw,hn,hi,hj,hm⟩ := packets hM hr hc
  refine ⟨u,hu,hs,hw,hn,fun k => ?_⟩
  have he (i : ι) : |flow z v (u (.inl i)) k| = 0 := by
    rw [pair_cut (i := i) (j := i) z (fun t ht => Or.inl (hi i t ht)) (hn _)]
    simp
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [he,sum_const_zero,zero_add]
  rw [show |flow z v 1 k| = |∑ i, if z i ≤ k then v i else 0| by
    simp only [flow,Pi.one_apply,one_smul],← hcut]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [pair_cut z (hj i j) (hn _)]
  split
  · rw [abs_mul,abs_of_nonneg (hu _ _)]
    exact hm i j
  exact le_rfl

variable {κ : Type*} [Fintype κ]

theorem axis_sign (z : ι → ℕ) {w : κ → ι → ℝ} (hw : ∀ i, ∑ j, w j i = 1)
    (k : ℕ) (h : ∑ j, |flow z v (w j) k| ≤ |flow z v 1 k|) (j : κ) :
    0 ≤ flow z v (w j) k * flow z v 1 k := by
  have he : (∑ j, flow z v (w j) k) = flow z v 1 k := by
    rw [← flow_sum,show ∑ j, w j = 1 by funext i; simp only [Finset.sum_apply,hw,Pi.one_apply]]
  rcases le_total 0 (flow z v 1 k) with ht|ht
  · apply mul_nonneg _ ht
    rw [abs_of_nonneg ht] at h
    have hg := single_le_sum (f := fun i => |flow z v (w i) k| - flow z v (w i) k)
      (fun i _ => sub_nonneg.mpr (le_abs_self _)) (mem_univ j)
    rw [sum_sub_distrib,he] at hg
    linarith only [h,hg,abs_nonneg (flow z v (w j) k)]
  apply mul_nonneg_of_nonpos_of_nonpos _ ht
  rw [abs_of_nonpos ht] at h
  have hg := single_le_sum (f := fun i => |flow z v (w i) k| + flow z v (w i) k)
    (fun i _ => neg_le_iff_add_nonneg.mp (neg_le_abs _)) (mem_univ j)
  rw [sum_add_distrib,he] at hg
  linarith only [h,hg,abs_nonneg (flow z v (w j) k)]

end UniqueCFT.Rigidity.Velocity.Circuit
end
