module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapTime
public import UniqueCFT.Analysis.Rigidity.Velocity.LogCoordinate
import Mathlib.Tactic.Ring

/-! Change from the unrestricted logarithm of chord length to that of
elapsed length. The cost does not depend on the number of sites or on
any bounds for the rates. Collapsed chords make no contribution. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}

theorem arc_norm_gap {x y : E} {L : ℝ} (h : ‖y‖ ≤ L) :
    |(Real.log ‖y‖-Real.log L) * ⟪x,y⟫| ≤ L*‖x‖ := by
  by_cases he : y = 0
  · rw [he,inner_zero_right,mul_zero,abs_zero]
    exact mul_nonneg ((norm_nonneg _).trans h) (norm_nonneg _)
  have hp := norm_pos_iff.mpr he
  rw [abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp h))]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
    (sub_nonneg.mpr (Real.log_le_log hp h))).trans ?_
  rw [mul_comm ‖x‖,← mul_assoc,mul_comm _ ‖y‖]
  exact mul_le_mul_of_nonneg_right
    ((LogBound.log_gap hp h).trans (sub_le_self _ hp.le)) (norm_nonneg _)

theorem arc_gap_cost (h : net J w = 0) (p : ℕ → E) :
    |charge p J w (fun q => Real.log ‖chord p q‖) -
      charge p J w (fun q => Real.log (duration p q))| ≤
        cost (fun k => ‖p (k+1)-p k‖) n Fin.val J w := by
  rw [charge,charge,←sum_sub_distrib,←duration_cost h p]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  rw [←sub_mul]
  exact arc_norm_gap (duration_chord p (mem_filter.mp hq).2.1.le)

theorem charge_div (p : ℕ → E) (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ)
    (k : ℕ × ℕ → ℝ) (b : ℝ) :
    charge p J w (fun q => k q/b) = charge p J w k / b := by
  rw [charge,charge,sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

theorem arc_gap_div (h : net J w = 0) (p : ℕ → E) (b : ℝ) :
    |charge p J w (fun q => Real.log ‖chord p q‖ / b) -
      charge p J w (fun q => Real.log (duration p q) / b)| ≤
        cost (fun k => ‖p (k+1)-p k‖) n Fin.val J w / |b| := by
  rw [charge_div,charge_div,←sub_div,abs_div]
  exact div_le_div_of_nonneg_right (arc_gap_cost h p) (abs_nonneg _)

end UniqueCFT.Rigidity.Velocity.Circuit
end
