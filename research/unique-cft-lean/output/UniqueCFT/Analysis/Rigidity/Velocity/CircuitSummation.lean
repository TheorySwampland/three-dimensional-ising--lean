module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTelescope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

/-! On a balanced packet, evaluating its atoms on a velocity is
the negative of the work of its flow along its occupied gaps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem gap_difference (V : ℕ → E) {a b : ℕ} (h : a ≤ b) :
    ∑ k ∈ Ico a b, (V (k+1)-V k) = V b-V a := by
  rw [sum_Ico_eq_sub _ h,sum_range_sub V,sum_range_sub V]
  abel

theorem gap_sum_at {n : ℕ} {z : ι → ℕ} {v : ι → E} {w : ι → ℝ}
    (hz : ∀ i, z i ≤ n) (h : net v w = 0) (V : ℕ → E) :
    (∑ i, ⟪w i • v i,V (z i)⟫) =
      -∑ q ∈ gaps (sites z w), ⟪flow z v w q.1,V q.2-V q.1⟫ := by
  have ht := gap_telescope hz h (fun k u => ⟪u,V (k+1)-V k⟫)
    (fun _ => inner_zero_left _)
  have he (q : ℕ × ℕ) (hq : q ∈ gaps (sites z w)) :
      ⟪flow z v w q.1,V q.2-V q.1⟫ =
        ∑ k ∈ Ico q.1 q.2, ⟪flow z v w q.1,V (k+1)-V k⟫ := by
    rw [←inner_sum,gap_difference V (mem_filter.mp hq).2.1.le]
  rw [sum_congr rfl he,ht]
  simp only [flow,sum_inner]
  rw [sum_comm]
  have hu (i : ι) :
      (∑ k ∈ range n, ⟪if z i ≤ k then w i • v i else 0,V (k+1)-V k⟫) =
        ⟪w i • v i,V n⟫ - ⟪w i • v i,V (z i)⟫ := by
    have hm : (range n).filter (fun k => z i ≤ k) = Ico (z i) n := by
      ext k
      rw [mem_filter,mem_range,mem_Ico,and_comm]
    have hi (k : ℕ) : ⟪if z i ≤ k then w i • v i else 0,V (k+1)-V k⟫ =
        if z i ≤ k then ⟪w i • v i,V (k+1)-V k⟫ else 0 := by
      split <;> simp
    simp only [hi]
    rw [←sum_filter,hm,←inner_sum,gap_difference V (hz i),inner_sub_right]
  rw [sum_congr rfl (fun i _ => hu i),sum_sub_distrib,←sum_inner]
  rw [show (∑ i, w i • v i) = 0 from h,inner_zero_left,zero_sub,neg_neg]

theorem gap_sum {n : ℕ} {v : Fin (n+1) → E} {w : Fin (n+1) → ℝ}
    (h : net v w = 0) (V : ℕ → E) :
    (∑ i, ⟪w i • v i,V i⟫) =
      -∑ q ∈ gaps (sites Fin.val w), ⟪flow Fin.val v w q.1,V q.2-V q.1⟫ :=
  gap_sum_at (z := Fin.val) (n := n) (fun i => Nat.le_of_lt_succ i.isLt) h V

end UniqueCFT.Rigidity.Velocity.Circuit
end
