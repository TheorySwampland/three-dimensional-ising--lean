module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTelescope
import Mathlib.Tactic.Abel

/-! Replacing each unoccupied stretch by its chord never increases
the transport cost of a balanced packet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gap_cost_at {n : ℕ} {z : ι → ℕ} {v : ι → E} {w : ι → ℝ}
    (hz : ∀ i, z i ≤ n) (h : net v w = 0) (p : ℕ → E) :
    (∑ q ∈ gaps (sites z w), ‖p q.2-p q.1‖ * ‖flow z v w q.1‖) ≤
      cost (fun i => ‖p (i+1)-p i‖) n z v w := by
  have he := gap_telescope hz h (fun k x => ‖p (k+1)-p k‖ * ‖x‖) (by simp)
  refine le_trans ?_ he.le
  refine sum_le_sum fun q hq => ?_
  have hq' := (mem_filter.mp hq).2.1.le
  have ht : ∑ k ∈ Ico q.1 q.2, (p (k+1)-p k) = p q.2-p q.1 := by
    rw [sum_Ico_eq_sub _ hq',sum_range_sub p,sum_range_sub p]
    abel
  rw [← sum_mul,← ht]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)

theorem gap_cost {n : ℕ} {v : Fin (n+1) → E} {w : Fin (n+1) → ℝ}
    (h : net v w = 0) (p : ℕ → E) :
    (∑ q ∈ gaps (sites Fin.val w), ‖p q.2-p q.1‖ * ‖flow Fin.val v w q.1‖) ≤
      cost (fun i => ‖p (i+1)-p i‖) n Fin.val v w :=
  gap_cost_at (fun i => Nat.le_of_lt_succ i.isLt) h p

end UniqueCFT.Rigidity.Velocity.Circuit
end
