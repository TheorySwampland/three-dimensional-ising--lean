module

public import UniqueCFT.Analysis.Rigidity.Velocity.Transport
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Algebra.BigOperators.Module

/-! Cost and action of ordered transport. Each cut is paid exactly
once in the path metric, and the direct chord can only be shorter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset

variable {n : ℕ} {v : ℕ → ℝ}

theorem transport_test (h : (∑ i ∈ range (n+1), v i) = 0) (f : ℕ → ℝ) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), transport v i j * (f i - f j) =
      ∑ i ∈ range (n+1), v i * f i := by
  simp only [mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i j => transport v i j * f j),←sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [←sum_mul,←sum_mul,transport_row h hi',transport_col h hi',←sub_mul]
  exact congrArg (· * f i) (posPart_sub_negPart (v i))

private theorem path_cost (n : ℕ) (f : ℕ → ℕ → ℝ) (d : ℕ → ℝ) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), f i j * (∑ k ∈ Ico i j, d k) =
      ∑ k ∈ range n, (∑ i ∈ range (k+1), ∑ j ∈ Ico (k+1) (n+1), f i j) * d k := by
  let g (i j k : ℕ) := if i ≤ k ∧ k < j then f i j * d k else 0
  calc
    _ = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ k ∈ range n, g i j k := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      have he : Ico i j = (range n).filter (fun k => i ≤ k ∧ k < j) := by
        ext
        simp only [mem_Ico,mem_filter,mem_range]
        omega
      rw [mul_sum,he,sum_filter]
    _ = ∑ k ∈ range n, ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), g i j k := by
      rw [sum_comm (s := range n) (t := range (n+1))]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      have he : range (k+1) = (range (n+1)).filter (fun i => i ≤ k) := by
        ext
        simp only [mem_filter,mem_range]
        omega
      have hf : Ico (k+1) (n+1) = (range (n+1)).filter (fun j => k < j) := by
        ext
        simp only [mem_filter,mem_range,mem_Ico]
        omega
      rw [he,hf,sum_mul,sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ≤ k
      · simp only [g,hi,true_and,↓reduceIte,sum_mul,sum_filter,ite_mul,zero_mul]
      simp only [g,hi,false_and,↓reduceIte,sum_const_zero]

theorem transport_cost (h : (∑ i ∈ range (n+1), v i) = 0) (d : ℕ → ℝ) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      transport v i j * (∑ k ∈ Ico (min i j) (max i j), d k) =
      ∑ k ∈ range n, |∑ i ∈ range (k+1), v i| * d k := by
  have he (i j : ℕ) : ∑ k ∈ Ico (min i j) (max i j), d k =
      (∑ k ∈ Ico i j, d k) + ∑ k ∈ Ico j i, d k := by
    rcases le_total i j with ht|ht
    · rw [min_eq_left ht,max_eq_right ht,Ico_eq_empty_of_le ht,sum_empty,add_zero]
    rw [min_eq_right ht,max_eq_left ht,Ico_eq_empty_of_le ht,sum_empty,zero_add]
  simp only [he,mul_add,sum_add_distrib]
  rw [sum_comm (f := fun i j => transport v i j * ∑ k ∈ Ico j i, d k),
    path_cost n (transport v) d,path_cost n (fun i j => transport v j i) d,←sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [←add_mul,←transport_cut h (mem_range.mp hk).le]
  simp only [sum_add_distrib]

variable {E : Type*} [NormedAddCommGroup E]

theorem transport_chord (h : (∑ i ∈ range (n+1), v i) = 0) (p : ℕ → E) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), transport v i j * ‖p i-p j‖ ≤
      ∑ k ∈ range n, |∑ i ∈ range (k+1), v i| * ‖p (k+1)-p k‖ := by
  rw [←transport_cost h (fun k => ‖p (k+1)-p k‖)]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (transport_nonneg v i j)
  have hd (u t : ℕ) (h' : u ≤ t) : ‖p u-p t‖ ≤ ∑ k ∈ Ico u t, ‖p (k+1)-p k‖ := by
    rw [←dist_eq_norm]
    exact (dist_le_Ico_sum_dist p h').trans_eq (sum_congr rfl fun k _ => by
      rw [dist_comm,dist_eq_norm])
  rcases le_total i j with ht|ht
  · rw [min_eq_left ht,max_eq_right ht]
    exact hd i j ht
  rw [min_eq_right ht,max_eq_left ht,norm_sub_rev]
  exact hd j i ht

end UniqueCFT.Rigidity.Velocity
end
