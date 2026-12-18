module

public import StressTensor.Shear.Turn.Harmonic
public import StressTensor.Shear.Tilt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The shear character identifies the angular evolutions at π/4
and π/2 with the actual diagonal frame and coordinate exchanges. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open Real UniqueCFT.Radial StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {i : Fin 3}

private theorem normal_eighth :
    planeNormal 0 1 (π/8) = -(Real.sqrt 2 * cos (π/8)) • tilt := by
  have h := Real.sin_sub (π/4) (π/8)
  rw [show π/4-π/8 = π/8 by ring,sin_pi_div_four,cos_pi_div_four] at h
  have hs := congrArg (fun t : ℝ => √2 * t) h
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hc := congrArg (fun t : ℝ => t * cos (π/8)) hsq
  have hs' := congrArg (fun t : ℝ => t * sin (π/8)) hsq
  rw [cos_pi_div_eight,sin_pi_div_eight] at h hs
  rw [cos_pi_div_eight] at hc
  rw [sin_pi_div_eight] at hs'
  funext k
  fin_cases k <;> norm_num [planeNormal,tilt,axis,Pi.single_apply] <;>
    linarith only [h,hs,hc,hs']

theorem exchange_eq (hi : i ≠ 2) (u : prim hμ hcf.1 d) (h : Sector hμ u.val)
    (hj : J hμ hcf d i 2 (J hμ hcf d i 2 u) = -u) :
    reflect hμ (axis 2 - axis i) u.val = (J hμ hcf d i 2 u).val := by
  have hh := turn_pair hμ hcf hi u (J hμ hcf d i 2 u) (b := 1)
    (one_smul ℝ _).symm (hj.trans (neg_one_smul ℝ u).symm) (π/4)
  have he : planeNormal i 2 (π/4) = (√2/2) • (axis 2 - axis i) := by
    rw [planeNormal,cos_pi_div_four,sin_pi_div_four,smul_sub]
  rw [turn_apply,h.third,he,reflect_normal_smul hμ _ (by positivity),
    show 2*1*(π/4) = π/2 by ring,cos_pi_div_two,sin_pi_div_two,zero_smul,one_smul,
    zero_add] at hh
  exact hh

theorem tilt_eq (u : prim hμ hcf.1 d) (h : Sector hμ u.val)
    (hj : J hμ hcf d 0 1 (J hμ hcf d 0 1 u) = (-4:ℝ) • u) :
    reflect hμ tilt u.val = -(1/2:ℝ) • (J hμ hcf d 0 1 u).val := by
  have hh := turn_pair hμ hcf (by decide : (0 : Fin 3) ≠ 1) u
    ((1/2:ℝ) • J hμ hcf d 0 1 u) (b := 2)
    (by rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul])
    (by rw [map_smul,hj,smul_smul,show (1/2:ℝ)*(-4) = -2 by norm_num]) (π/8)
  have hc : 0 < cos (π/8) := by rw [cos_pi_div_eight]; positivity
  have hn : -(√2 * cos (π/8)) ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [turn_apply,h.second,map_neg,normal_eighth,reflect_normal_smul hμ _ hn,
    show 2*2*(π/8) = π/2 by ring,cos_pi_div_two,sin_pi_div_two,zero_smul,
    one_smul,zero_add,Submodule.coe_smul_of_tower] at hh
  rw [neg_smul (1/2 : ℝ) (J hμ hcf d 0 1 u).val,← hh,neg_neg]

end StressTensor.Shear
end
