module

public import UniqueCFT.Conformal.Radial.DifferenceMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every sufficiently high translation difference of a local magnetic
observable has exactly vanishing low radial coordinates. At each enclosing
radius it is the difference of a family of nested transmissions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling Filter Set QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (log)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x : Ambient μ} {k : ℕ}

namespace Difference

theorem shift_step (v : Point 2) (x : Ambient μ) (k : ℕ) (t : ℝ) :
    step (fun s : ℝ => shiftLp hμ (s • v) x) k t =
      shiftLp hμ (t • v) ((((shiftLp hμ v).toLinearMap-1 : Module.End ℝ (Ambient μ)) ^ k) x) := by
  induction k generalizing t with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    have h := fun s => ih s
    simp only [step,h,add_smul,one_smul,pow_succ']
    rw [← shiftLp_add]
    exact (map_sub (shiftLp hμ (t • v)) _ _).symm

theorem shell_shift (hr : 0 < r) (hR : 0 < R) (hx : x ∈ localSpace μ (inside r))
    {v : Point 2} {t : ℝ} (hv : r/R + radius (t • R⁻¹ • v) ≤ 1) :
    shell hcf.1 R (shiftLp hμ (t • v) x) =
      transmit hμ hcf.1 (t • R⁻¹ • v) (r/R) (shell hcf.1 r x) := by
  have hi := move_inside hcf.1 hx (log r)
  rw [Real.exp_neg,Real.exp_log hr,inv_mul_cancel₀ hr.ne'] at hi
  rw [shell_apply,shell_apply,transmit_project hμ hcf (div_pos hr hR) hv hi,
    place_apply,← move_add,Real.log_div hr.ne' hR.ne',neg_sub,sub_add_cancel,
    move_shift,Real.exp_neg,Real.exp_log hR,smul_comm]

private theorem window (hr : 0 < r) (v : Point 2) (hR : r+(k:ℝ)*radius v ≤ R)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) k) : r/R + radius (t • R⁻¹ • v) ≤ 1 := by
  have hp : 0 ≤ radius v := Real.sqrt_nonneg _
  have hR' : 0 < R := lt_of_lt_of_le (add_pos_of_pos_of_nonneg hr (by positivity)) hR
  have hb : radius (t • v) ≤ (k:ℝ)*radius v := by
    rcases ht.1.eq_or_lt with e|h
    · rw [← e,zero_smul,show radius (0:Point 2) = 0 by simp [radius]]
      positivity
    · rw [radius_scale h]
      exact mul_le_mul_of_nonneg_right ht.2 hp
  rw [smul_comm,radius_scale (inv_pos.mpr hR'),inv_mul_eq_div,← add_div]
  exact (div_le_one hR').mpr ((add_le_add_right hb r).trans hR)

theorem shell_step (v : Point 2) (hk : d < (k:ℝ)) (hr : 0 < r)
    (hx : x ∈ localSpace μ (inside r)) (hR : r+(k:ℝ)*radius v ≤ R) :
    coordinate hcf.1 d R ((((shiftLp hμ v).toLinearMap-1 : Module.End ℝ (Ambient μ)) ^ k) x) = 0 := by
  have hp : 0 ≤ radius v := Real.sqrt_nonneg _
  have hR' : 0 < R := lt_of_lt_of_le (add_pos_of_pos_of_nonneg hr (by positivity)) hR
  have hv := window hr v hR
  have hh := shift_step hμ v x k 0
  rw [zero_smul,shiftLp_zero] at hh
  have he : step (fun t => shell hcf.1 R (shiftLp hμ (t • v) x)) k 0 =
      operator hμ hcf.1 (r/R) (R⁻¹ • v) k (shell hcf.1 r x) := by
    rw [operator_apply]
    exact congr fun t ht => shell_shift hμ hcf hr hR' hx (hv t (by simpa using ht))
  rw [coordinate_apply,← hh]
  have hm := map (shell hcf.1 R).toLinearMap (fun t : ℝ => shiftLp hμ (t • v) x) k 0
  rw [show shell hcf.1 R (step (fun t : ℝ => shiftLp hμ (t • v) x) k 0) = _
    from hm.trans he,operator_zero hμ hcf (div_pos hr hR') hk hv,smul_zero]

end Difference

theorem difference_zero (v : Point 2) (hk : d < (k:ℝ)) (hr : 0 < r)
    (hx : x ∈ localSpace μ (inside r)) :
    HasCoordinate hcf.1 d ((((shiftLp hμ v).toLinearMap-1 : Module.End ℝ (Ambient μ)) ^ k) x) 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (r+(k:ℝ)*radius v)] with R hR
  exact (Difference.shell_step hμ hcf v hk hr hx hR).symm

end UniqueCFT.Radial
end
