module

public import UniqueCFT.Geometry.LoopEntropy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Normalization of the finite entropy difference. Only absolute
continuity on the single moving angular sector is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.LoopEntropy

open MeasureTheory Real
variable {X : Type*}

def Regular (q : LoopEntropy X) : Prop :=
  AbsolutelyContinuousOnInterval q.F (3 * angleWidth) (4 * angleWidth)

/-- The disk perimeter subtraction gives a constant angular rate. -/
theorem increment (q : LoopEntropy X) (h : q.Regular) (Rfee xfee : ℝ) :
    (q.S q.inside - Rfee) + (q.S q.outsideᶜ - xfee) =
      16 * (∫ ψ in (3 * angleWidth)..(4 * angleWidth),
        deriv q.F ψ - (Rfee + xfee) / (2 * π)) + q.observable := by
  unfold Regular at h
  rw [intervalIntegral.integral_sub h.intervalIntegrable_deriv intervalIntegrable_const,
    h.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul]
  have he : 16 * ((4 * angleWidth - 3 * angleWidth) * ((Rfee + xfee) / (2 * π))) =
      Rfee + xfee := by
    have hπ := pi_pos.ne'
    unfold angleWidth
    field_simp
    ring
  linarith only [he, q.disk_sum]

end UniqueCFT.Geometry.LoopEntropy
end
