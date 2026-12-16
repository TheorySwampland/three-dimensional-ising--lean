module

public import UniqueCFT.Analysis.Rigidity.Velocity.Circuit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Linearity and transport estimates for an ordered family of charges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι κ E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ → ℝ} {c : ℝ}

theorem net_add (v : ι → E) (w u : ι → ℝ) :
    net v (w+u) = net v w + net v u := by
  simp only [net,Pi.add_apply,add_smul,sum_add_distrib]

theorem net_sum (v : ι → E) (s : Finset κ) (u : κ → ι → ℝ) :
    net v (∑ j ∈ s, u j) = ∑ j ∈ s, net v (u j) := by
  simp only [net,Finset.sum_apply,Finset.sum_smul]
  rw [sum_comm]

theorem net_smul (v : ι → E) (c : ℝ) (w : ι → ℝ) :
    net v (c • w) = c • net v w := by
  simp only [net,Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum]

theorem flow_add (z : ι → ℕ) (v : ι → E) (w u : ι → ℝ) (k : ℕ) :
    flow z v (w+u) k = flow z v w k + flow z v u k := by
  rw [flow,flow,flow,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp only [Pi.add_apply,add_smul,add_zero]

theorem flow_sum (z : ι → ℕ) (v : ι → E) (s : Finset κ) (u : κ → ι → ℝ) (k : ℕ) :
    flow z v (∑ j ∈ s, u j) k = ∑ j ∈ s, flow z v (u j) k := by
  simp only [flow,Finset.sum_apply,Finset.sum_smul]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun i _ => by by_cases h : z i ≤ k <;> simp [h]

theorem flow_smul (z : ι → ℕ) (v : ι → E) (c : ℝ) (w : ι → ℝ) (k : ℕ) :
    flow z v (c • w) k = c • flow z v w k := by
  rw [flow,flow,smul_sum]
  exact sum_congr rfl fun i _ => by
    split <;> simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_zero]

theorem move_nonneg (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ) (v : ι → E)
    (w : ι → ℝ) (a : ℕ) : 0 ≤ move d n z v w a :=
  sum_nonneg fun k _ => mul_nonneg (hd k) (norm_nonneg _)

theorem move_add (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ) (v : ι → E)
    (w u : ι → ℝ) (a : ℕ) :
    move d n z v (w+u) a ≤ move d n z v w a + move d n z v u a := by
  rw [move,move,move,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_add,flow_add,net_add]
  refine mul_le_mul_of_nonneg_left ?_ (hd k)
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  congr 1
  split <;> abel

theorem move_smul (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E)
    (hc : 0 ≤ c) (w : ι → ℝ) (a : ℕ) :
    move d n z v (c • w) a = c * move d n z v w a := by
  rw [move,move,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [flow_smul,net_smul,mul_left_comm c,← norm_smul_of_nonneg hc]
  congr 2
  split <;> simp only [smul_sub,smul_zero]

end UniqueCFT.Rigidity.Velocity.Circuit
end
