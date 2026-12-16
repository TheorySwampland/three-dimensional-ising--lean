module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCombine
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The cost of moving packets to anchors controls the change in
ordered transportation cost, including after any reweighting. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ → ℝ} {w : ι → ℝ} {u : κ → ι → ℝ} {r : κ → ℝ}

theorem cost_nonneg (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) :
    0 ≤ cost d n z v w := sum_nonneg fun i _ => mul_nonneg (hd i) (norm_nonneg _)

def gap (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E)
    (u : κ → ι → ℝ) (a : κ → ℕ) (r : κ → ℝ) :=
  ∑ k ∈ range n, d k * ‖flow z v (combine u r) k - flow a (fun i => net v (u i)) r k‖

theorem gap_bound (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ) (v : ι → E)
    (u : κ → ι → ℝ) (a : κ → ℕ) (hr : ∀ j, 0 ≤ r j) :
    gap d n z v u a r ≤ ∑ j, r j * move d n z v (u j) (a j) := by
  unfold gap move
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset κ))]
  refine sum_le_sum fun k _ => ?_
  rw [combine,flow_sum]
  change d k * ‖(∑ j, flow z v (r j • u j) k) -
    ∑ j, if a j ≤ k then r j • net v (u j) else 0‖ ≤ _
  rw [← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hd k)).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [flow_smul,mul_left_comm (r j),← norm_smul_of_nonneg (hr j)]
  congr 2
  split <;> simp only [smul_sub,smul_zero]

theorem cost_combine (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ) (v : ι → E)
    (u : κ → ι → ℝ) (a : κ → ℕ) (hr : ∀ j, 0 ≤ r j) :
    cost d n z v (combine u r) ≤ (∑ j, r j * move d n z v (u j) (a j)) +
      cost d n a (fun i => net v (u i)) r := by
  refine le_trans ?_ (add_le_add_left (gap_bound hd n z v u a hr) _)
  rw [cost,gap,cost,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (hd k)

theorem move_combine (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ) (v : ι → E)
    (u : κ → ι → ℝ) (a : κ → ℕ) (hr : ∀ j, 0 ≤ r j) (b : ℕ) :
    move d n z v (combine u r) b ≤ (∑ j, r j * move d n z v (u j) (a j)) +
      move d n a (fun i => net v (u i)) r b := by
  refine le_trans ?_ (add_le_add_left (gap_bound hd n z v u a hr) _)
  rw [move,gap,move,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_add,net_combine]
  refine mul_le_mul_of_nonneg_left ?_ (hd k)
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  rw [sub_add_sub_cancel]

theorem cost_shift (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ) (v : ι → E)
    (a : κ → ℕ) (hs : ∀ i, ∑ j, u j i = w i) :
    cost d n a (fun i => net v (u i)) 1 ≤ (∑ j, move d n z v (u j) (a j)) +
      cost d n z v w := by
  have h := gap_bound hd n z v u a (r := 1) (fun _ => zero_le_one)
  have hw : combine u 1 = w := by
    ext i
    simp only [combine_apply,Pi.one_apply,one_mul,hs]
  unfold gap at h
  simp only [hw,Pi.one_apply,one_mul] at h
  refine le_trans ?_ (add_le_add_left h _)
  rw [cost,cost,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_add,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (hd k)

end UniqueCFT.Rigidity.Velocity.Circuit
end
