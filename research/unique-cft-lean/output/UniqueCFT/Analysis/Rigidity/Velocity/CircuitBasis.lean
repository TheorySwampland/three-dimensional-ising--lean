module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitParcel
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity

/-! Parseval's identity for the projected parcels and a bound on
the cost of moving them. Only the square root of the dimension is
lost in passing from the Euclidean norm to coordinate absolute values. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ} {ε : ℝ}
    [Fintype ι]

theorem axis_count (B : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ r, |⟪B r,x⟫| ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have ht := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun r => |⟪B r,x⟫|)
  simpa only [sq_abs,card_univ,B.sum_sq_inner_right,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    using ht

theorem parcel_total (B : OrthonormalBasis ι ℝ E) (p : ℕ → E) (hJ : net J w = 0) :
    ∑ r, ∑ i, ∑ j, parcel J w (B r) i j * ‖p i-p j‖ ≤
      Real.sqrt (Fintype.card ι) * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  refine (sum_le_sum (s := univ) fun r _ => parcel_cost p hJ (B r)).trans ?_
  rw [sum_comm,cost,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [←sum_mul,mul_comm ‖p (k+1)-p k‖,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (axis_count B _) (norm_nonneg _)

theorem parcel_work (B : OrthonormalBasis ι ℝ E) (hJ : net J w = 0)
    (U : Fin (n+1) → E) :
    ∑ r, ∑ i, ∑ j, parcel J w (B r) i j * ⟪B r,U i-U j⟫ =
      ∑ i, w i * ⟪J i,U i⟫ := by
  have ht (r : ι) := parcel_test hJ (B r) fun i => ⟪B r,U i⟫
  simp only [inner_sub_right,ht]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,←mul_sum,real_inner_comm (J i),B.sum_inner_mul_inner]

end UniqueCFT.Rigidity.Velocity.Circuit
end
