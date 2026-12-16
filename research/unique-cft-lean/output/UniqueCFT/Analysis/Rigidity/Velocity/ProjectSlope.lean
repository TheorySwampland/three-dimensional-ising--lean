module

public import UniqueCFT.Analysis.Rigidity.Velocity.Switch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A geometric tail estimate for both endpoints of a linear
velocity interpolant. The resulting loss in the logarithmic
derivative is linear in the value of the observable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C M q R δ t a : ℝ} {u v w x : E} {i : ℕ}

theorem within_interpolate (ha : a ∈ Icc (0:ℝ) 1) (hu : ‖u-w‖ ≤ M) (hv : ‖v-w‖ ≤ M) :
    ‖interpolate a u v-w‖ ≤ M := by
  rw [← dist_eq_norm]
  exact mem_closedBall.mp (convex_closedBall w M
    (mem_closedBall.mpr (by rwa [dist_eq_norm] : dist u w ≤ M))
    (mem_closedBall.mpr (by rwa [dist_eq_norm] : dist v w ≤ M))
    (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a))

theorem interpolate_tail (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hδ : 0 ≤ δ)
    (ha : a ∈ Icc (0:ℝ) 1) (ht : q^(i+1)*R ≤ t)
    (hu : ‖w-u‖ ≤ (2*δ/(1-q))*(q^i*R))
    (hv : ‖w-v‖ ≤ (2*δ/(1-q))*(q^(i+1)*R)) :
    ‖w-interpolate a u v‖ ≤ (2*δ/(1-q)/q)*t := by
  have hp := hq.1
  have hd : 0 ≤ 2*δ/(1-q) := div_nonneg (by positivity) (sub_nonneg.mpr hq.2.le)
  have hb : q^(i+1)*R ≤ q^i*R := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hp.le _) hq.2.le) hR.le
  have he : (2*δ/(1-q))*(q^i*R) ≤ (2*δ/(1-q)/q)*t := by
    rw [div_mul_eq_mul_div (2*δ/(1-q)) q t,le_div_iff₀ hp,mul_assoc,mul_right_comm (q^i),← pow_succ]
    exact mul_le_mul_of_nonneg_left ht hd
  rw [norm_sub_rev]
  refine (within_interpolate ha ?_ ?_).trans he
  · rwa [norm_sub_rev]
  rw [norm_sub_rev]
  exact hv.trans (mul_le_mul_of_nonneg_left hb hd)

theorem derivative_transfer (ht : 0 < F x) (hF : ‖fderiv ℝ F x‖ ≤ 1)
    (hu : ‖v-u‖ ≤ M*F x)
    (hv : (-Real.log (F x)-C)*F x ≤ fderiv ℝ F x v)
    (hl : 2*(C+M) ≤ -Real.log (F x)) :
    (-Real.log (F x)/2)*F x ≤ fderiv ℝ F x u := by
  have hh := ((fderiv ℝ F x).le_opNorm (v-u)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hF).trans hu)
  rw [map_sub,Real.norm_eq_abs] at hh
  linarith only [hv,(abs_le.mp hh).2,mul_le_mul_of_nonneg_right hl ht.le]

end UniqueCFT.Rigidity.Velocity.Pass
end
