module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitBasic
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSparse
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Expand nonnegative weights on a family of packets back into the
original indices. The support bound multiplies under this operation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι κ τ E Y : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {w : ι → ℝ} {u : κ → ι → ℝ} {r : κ → ℝ} {N : ℕ}

def combine (u : κ → ι → ℝ) (r : κ → ℝ) : ι → ℝ := ∑ j, r j • u j

omit [Fintype ι] in
theorem combine_nonneg (hu : ∀ j i, 0 ≤ u j i) (hr : ∀ j, 0 ≤ r j) (i : ι) :
    0 ≤ combine u r i := by
  rw [combine,Finset.sum_apply]
  exact sum_nonneg fun j _ => mul_nonneg (hr j) (hu j i)

omit [Fintype ι] in
theorem combine_apply (u : κ → ι → ℝ) (r : κ → ℝ) (i : ι) :
    combine u r i = ∑ j, r j * u j i := by simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

omit [Fintype ι] in
theorem combine_split (hs : ∀ i, ∑ j, u j i = w i) {q : τ → κ → ℝ}
    (hq : ∀ j, ∑ t, q t j = 1) (i : ι) :
    ∑ t, combine u (q t) i = w i := by
  simp only [combine_apply]
  rw [sum_comm]
  simp only [← sum_mul,hq,one_mul,hs]

theorem net_combine (v : ι → E) (u : κ → ι → ℝ) (r : κ → ℝ) :
    net v (combine u r) = net (fun j => net v (u j)) r := by
  rw [combine,net_sum]
  exact sum_congr rfl fun j _ => net_smul _ _ _

theorem net_split (v : ι → E) (hs : ∀ i, ∑ j, u j i = w i) :
    net (fun j => net v (u j)) 1 = net v w := by
  rw [← net_combine]
  congr 1
  ext i
  simp only [combine_apply,Pi.one_apply,one_mul,hs]

theorem net_map (P : E →ₗ[ℝ] Y) (v : ι → E) (w : ι → ℝ) :
    net (P ∘ v) w = P (net v w) := by
  simp only [net,Function.comp_apply,map_sum,map_smul]

theorem flow_map (P : E →ₗ[ℝ] Y) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (k : ℕ) :
    flow z (P ∘ v) w k = P (flow z v w k) := by
  rw [flow,flow,map_sum]
  exact sum_congr rfl fun i _ => by split <;> simp only [Function.comp_apply,map_smul,map_zero]

theorem size_split (hu : ∀ j i, 0 ≤ u j i) (hs : ∀ i, ∑ j, u j i = w i)
    (j : κ) : size (u j) ≤ size w := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  rw [← hs]
  exact ne_of_gt ((lt_of_le_of_ne (hu j i) (Ne.symm hn)).trans_le
    (single_le_sum (f := fun k => u k i) (fun k _ => hu k i) (mem_univ j)))

theorem size_combine (h : ∀ j, size (u j) ≤ N) (r : κ → ℝ) :
    size (combine u r) ≤ size r * N := by
  let S := univ.filter fun j => r j ≠ 0
  let T := fun j => univ.filter fun i => u j i ≠ 0
  have he : (univ.filter fun i => combine u r i ≠ 0) ⊆ S.biUnion T := by
    intro i hi
    have hn := (mem_filter.mp hi).2
    rw [combine_apply] at hn
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul hj⟩,
      mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul hj⟩⟩
  exact (card_le_card he).trans (card_biUnion_le_card_mul S T N (fun j _ => h j))

end UniqueCFT.Rigidity.Velocity.Circuit
end
