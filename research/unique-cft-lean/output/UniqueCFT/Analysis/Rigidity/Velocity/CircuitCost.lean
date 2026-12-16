module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Orthogonal projection does not increase transport cost. Opening a
family of packets after a second decomposition charges their original
moves only once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι κ τ E Y : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ → ℝ} {w : ι → ℝ} {u : κ → ι → ℝ} {r : τ → κ → ℝ}

theorem cost_map (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ)
    (P : E →ₗ[ℝ] Y) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) :
    cost d n z (P ∘ v) w ≤ cost d n z v w := by
  refine sum_le_sum fun k _ => ?_
  rw [flow_map]
  exact mul_le_mul_of_nonneg_left (hP _) (hd k)

theorem flow_null (L : E →ₗ[ℝ] ℝ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ)
    (h : ∀ i, L (v i) = 0) (k : ℕ) : L (flow z v w k) = 0 := by
  rw [← flow_map]
  simp only [flow,Function.comp_apply,h,smul_zero,ite_self,sum_const_zero]

theorem net_null (L : E →ₗ[ℝ] ℝ) (v : ι → E) (w : ι → ℝ)
    (h : ∀ i, L (v i) = 0) : L (net v w) = 0 := by
  rw [← net_map]
  simp only [net,Function.comp_apply,h,smul_zero,sum_const_zero]

theorem cost_reverse (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ)
    (P : E →ₗ[ℝ] Y) (L : E →ₗ[ℝ] ℝ) (hP : ∀ x, ‖x‖ ≤ ‖P x‖+|L x|)
    (h : ∀ i, L (v i) = 0) : cost d n z v w ≤ cost d n z (P ∘ v) w := by
  refine sum_le_sum fun k _ => ?_
  rw [flow_map]
  refine mul_le_mul_of_nonneg_left ?_ (hd k)
  simpa only [flow_null L z v w h k,abs_zero,add_zero] using hP (flow z v w k)

theorem net_reverse (v : ι → E) (w : ι → ℝ)
    (P : E →ₗ[ℝ] Y) (L : E →ₗ[ℝ] ℝ) (hP : ∀ x, ‖x‖ ≤ ‖P x‖+|L x|)
    (h : ∀ i, L (v i) = 0) (hn : net (P ∘ v) w = 0) : net v w = 0 := by
  have hx := hP (net v w)
  rw [net_null L v w h,← net_map,hn,norm_zero,abs_zero,add_zero] at hx
  exact norm_le_zero_iff.mp hx

private theorem merge_sum (h1 : ∀ j, ∑ t, r t j = 1) (f : κ → ℝ) :
    (∑ t, ∑ j, r t j * f j) = ∑ j, f j := by
  rw [sum_comm]
  simp only [← sum_mul,h1,one_mul]

theorem cost_expand (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ) (v : ι → E)
    (u : κ → ι → ℝ) (a : κ → ℕ) (hr : ∀ t j, 0 ≤ r t j) (h1 : ∀ j, ∑ t, r t j = 1) :
    (∑ t, cost d n z v (combine u (r t))) ≤ (∑ j, move d n z v (u j) (a j)) +
      ∑ t, cost d n a (fun i => net v (u i)) (r t) := by
  refine (sum_le_sum (s := univ) (fun t _ => cost_combine hd n z v u a (hr t))).trans_eq ?_
  rw [sum_add_distrib,merge_sum h1]

theorem move_expand (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ) (v : ι → E)
    (u : κ → ι → ℝ) (a : κ → ℕ) (hr : ∀ t j, 0 ≤ r t j) (h1 : ∀ j, ∑ t, r t j = 1)
    (b : τ → ℕ) :
    (∑ t, move d n z v (combine u (r t)) (b t)) ≤ (∑ j, move d n z v (u j) (a j)) +
      ∑ t, move d n a (fun i => net v (u i)) (r t) (b t) := by
  refine (sum_le_sum (s := univ) (fun t _ => move_combine hd n z v u a (hr t) (b t))).trans_eq ?_
  rw [sum_add_distrib,merge_sum h1]

end UniqueCFT.Rigidity.Velocity.Circuit
end
