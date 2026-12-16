module

public import UniqueCFT.Analysis.Rigidity.Contraction
import Mathlib.Tactic.Linarith

/-! Norm inequalities for nonlinear perturbations of a hyperbolic
linear step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gauge

open Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E}
    {S : Split A} (g : Gauge S)

theorem nonneg (x : E) : 0 ≤ g.size x := (norm_nonneg _).trans (g.lower _)

theorem zero : g.size 0 = 0 :=
  le_antisymm ((g.upper _).trans_eq (by rw [norm_zero,mul_zero])) (g.nonneg _)

theorem control_nonneg : 0 ≤ g.C := zero_le_one.trans g.control

def factor := g.C * (‖S.stable‖ + ‖S.unstable‖)

theorem factor_nonneg : 0 ≤ g.factor :=
  mul_nonneg g.control_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem transverse_le (x : E) :
    g.size (S.stable x) + g.size (S.unstable x) ≤ g.factor * ‖x‖ := by
  refine (add_le_add (g.upper _) (g.upper _)).trans ?_
  rw [← mul_add,factor,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (S.stable.le_opNorm _) (S.unstable.le_opNorm _))
    g.control_nonneg

theorem stable_error (x y : E) :
    g.size (S.stable y) ≤ (1-g.gap) * g.size (S.stable x) + g.factor * ‖y-A x‖ := by
  have h := g.triangle (A (S.stable x)) (S.stable (y-A x))
  rw [show A (S.stable x) + S.stable (y-A x) = S.stable y by
    rw [map_sub,S.stable_comm,add_sub_cancel]] at h
  apply h.trans
  exact add_le_add (g.stable x)
    ((le_add_of_nonneg_right (g.nonneg _)).trans (g.transverse_le _))

theorem unstable_error (x y : E) :
    g.size (S.unstable x) ≤ (1-g.gap) * g.size (S.unstable y) + g.factor * ‖y-A x‖ := by
  have h := g.triangle (S.unstable y) (S.unstable (A x-y))
  rw [show S.unstable y + S.unstable (A x-y) = A (S.unstable x) by
    rw [map_sub,S.unstable_comm,add_sub_cancel]] at h
  have hu : g.size (S.unstable (A x-y)) ≤ g.factor * ‖y-A x‖ := by
    rw [norm_sub_rev]
    exact (le_add_of_nonneg_left (g.nonneg _)).trans (g.transverse_le _)
  apply (g.unstable x).trans
  apply (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr g.small)).trans
  rw [mul_add]
  exact add_le_add le_rfl ((mul_le_of_le_one_left (g.nonneg _)
    (sub_le_self _ g.pos.le)).trans hu)

end UniqueCFT.Rigidity.Gauge
end
