module

public import UniqueCFT.Analysis.Rigidity.Velocity.TransportCost
public import UniqueCFT.Analysis.Rigidity.Velocity.Current
import Mathlib.Analysis.Real.Sqrt

/-! Coordinate transports reassemble the work of a vector charge.
Their total length in the path metric loses at most the square root
of the dimension, regardless of the number of charges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {J : ℕ → E} {n : ℕ} (e : OrthonormalBasis ι ℝ E)

omit [Fintype ι] in
private theorem projected_sum (hJ : (∑ i ∈ range (n+1), J i) = 0) (t : E) :
    (∑ i ∈ range (n+1), ⟪t,J i⟫) = 0 := by
  rw [←inner_sum,hJ,inner_zero_right]

theorem transport_basis_action (hJ : (∑ i ∈ range (n+1), J i) = 0) (V : ℕ → E) :
    ∑ t, ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      transport (fun k => ⟪e t,J k⟫) i j * ⟪e t,V i-V j⟫ =
        ∑ i ∈ range (n+1), ⟪J i,V i⟫ := by
  have hp (t : ι) := transport_test (projected_sum hJ (e t)) (fun i => ⟪e t,V i⟫)
  simp only [inner_sub_right,hp]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (e.sum_inner_mul_inner (J i) (V i))
  exact sum_congr rfl fun t _ => congrArg (· * ⟪e t,V i⟫) (real_inner_comm _ _)

private theorem mass_coordinates (x : E) :
    ∑ t, |⟪e t,x⟫| ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : ι => (1:ℝ)) (fun t => |⟪e t,x⟫|)
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs,
    e.sum_sq_inner_right,Real.sqrt_sq (norm_nonneg x)] using h

theorem basis_fare (p J : ℕ → E) (n : ℕ) :
    ∑ t, ∑ k ∈ range n, |∑ i ∈ range (k+1), ⟪e t,J i⟫| * ‖p (k+1)-p k‖ ≤
      Real.sqrt (Fintype.card ι) * fare p J n := by
  rw [fare,mul_sum,sum_comm]
  refine sum_le_sum fun k _ => ?_
  simp only [←inner_sum,←sum_mul]
  rw [mul_left_comm (Real.sqrt _) ‖p (k+1)-p k‖,mul_comm ‖p (k+1)-p k‖]
  exact mul_le_mul_of_nonneg_right (mass_coordinates e _) (norm_nonneg _)

theorem transport_basis_fare (hJ : (∑ i ∈ range (n+1), J i) = 0) (p : ℕ → E) :
    ∑ t, ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      transport (fun k => ⟪e t,J k⟫) i j *
        (∑ k ∈ Ico (min i j) (max i j), ‖p (k+1)-p k‖) ≤
          Real.sqrt (Fintype.card ι) * fare p J n := by
  refine le_of_eq_of_le (sum_congr rfl fun t _ => ?_) (basis_fare e p J n)
  exact transport_cost (projected_sum hJ (e t)) (fun k => ‖p (k+1)-p k‖)

theorem transport_basis_chord (hJ : (∑ i ∈ range (n+1), J i) = 0) (p : ℕ → E) :
    ∑ t, ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      transport (fun k => ⟪e t,J k⟫) i j * ‖p i-p j‖ ≤
        Real.sqrt (Fintype.card ι) * fare p J n :=
  (sum_le_sum fun t _ => transport_chord (projected_sum hJ (e t)) p).trans (basis_fare e p J n)

end UniqueCFT.Rigidity.Velocity
end
