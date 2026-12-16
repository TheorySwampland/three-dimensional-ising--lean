module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveLocated
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveSize
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith

/-! Eliminate the terminal error at the limit of the projections.
This pins the origin and controls the radial component on the entire
punctured ball, independently of the residual's zero set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set LogBound Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E → Set (E × ℝ)} {C R : ℝ} {x u : E}

theorem located_exact (hC : 0 ≤ C) :
    (∀ h ∈ located H C x, 0 ≤ ⟪h.1,u⟫+h.2) ↔
    (∀ h ∈ H x, 0 ≤ ⟪h.1,u⟫+h.2) ∧ ‖u-frequency x • x‖ ≤ C*‖x‖ := by
  simpa only [zero_mul,add_zero] using
    (located_iff (H := H) (x := x) (u := u) hC (show (0:ℝ) ≤ 0 from le_rfl))

theorem located_zero (hC : 0 ≤ C)
    (h : ∀ g ∈ located H C 0, 0 ≤ ⟪g.1,u⟫+g.2) : u = 0 := by
  simpa only [smul_zero,sub_zero,norm_zero,mul_zero,norm_le_zero_iff] using
    ((located_exact hC).mp h).2

theorem located_radial (hC : 0 ≤ C) (hR : C < -Real.log R)
    (hx : x ∈ closedBall (0:E) R) (hne : x ≠ 0)
    (h : ∀ g ∈ located H C x, 0 ≤ ⟪g.1,u⟫+g.2) :
    0 < ⟪x,u⟫ := by
  have hp := norm_pos_iff.mpr hne
  have he := ((located_exact hC).mp h).2
  have hv := (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left he hp.le)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hv
  have ht : C < frequency x := hR.trans_le
    (neg_le_neg (Real.log_le_log hp (mem_closedBall_zero_iff.mp hx)))
  linarith only [(abs_le.mp hv).1,mul_lt_mul_of_pos_right ht (sq_pos_of_pos hp)]

end UniqueCFT.Rigidity.Velocity.Grove
end
