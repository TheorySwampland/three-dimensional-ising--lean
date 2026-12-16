module

public import UniqueCFT.Entropy.Loop.Fillet.Equation
public import UniqueCFT.Lattice.Loop.Fillet.Cesaro
public import UniqueCFT.Lattice.Loop.ForceIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Untested first variations on the same physical lattice. A common
flat endpoint subtraction gives the pressure increment with no
uncalibrated additive constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep
open Entropy.Sweep.Shoulder Entropy.Sweep.Shoulder.Fillet WingMotion

variable {ν : CriticalState} {s u r β η F a b : ℝ}
    (hi : UnitForce (planeEntropy ν) η)
    (hg : Balance (planeEntropy ν) η)
    (hf : ForceControl (planeForce ν) η F)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) (hη : η ≤ 1/2)

include hi hg hf hs hu hb hη in
theorem plane_angle_increment (hr : s ≤ r) :
    IntegrableOn (radiusRate (planeEntropy ν) u β) (Ioc s r) ∧
    angleWork (planeEntropy ν) r u β - angleWork (planeEntropy ν) s u β =
      ∫ t in Ioc s r, radiusRate (planeEntropy ν) u β t := by
  have hr' := hs.trans_le hr
  have hd := (depth_range hr' hu hb.1 (angle_small ⟨hb.1.le,hb.2.trans hη⟩)).1
  exact angleWork_sub (planeStripEntropy ν) hi hg hf hs hu hb hη (planeExteriorDecay ν) hr
    (fun _ he => plane_platform_cesaro ν (add_pos hr' hu) hd he)

include hi hg hf hb hη in
theorem plane_angle_log (hab : a ≤ b) (y : ℝ) :
    IntegrableOn (fun x => radiusRate (planeEntropy ν) (exp y) β (exp x) * exp x) (Ioc a b) ∧
    angleWork (planeEntropy ν) (exp b) (exp y) β - angleWork (planeEntropy ν) (exp a) (exp y) β =
      ∫ x in Ioc a b, radiusRate (planeEntropy ν) (exp y) β (exp x) * exp x := by
  have he := exp_le_exp.mpr hab
  obtain ⟨hj,hh⟩ := plane_angle_increment hi hg hf (exp_pos a) (exp_pos y) hb hη he
  have hd := fun r (_ : r ∈ Ioo (min a b) (max a b)) => hasDerivAt_exp r
  have hn := fun r (_ : r ∈ Ioo (min a b) (max a b)) => (exp_pos r).le
  rw [←intervalIntegrable_iff_integrableOn_Ioc_of_le he] at hj
  rw [hh,←intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    ←intervalIntegral.integral_of_le hab,←intervalIntegral.integral_of_le he]
  exact ⟨(intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    continuous_exp.continuousOn hd hn).mpr hj,
    (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := radiusRate (planeEntropy ν) (exp y) β) continuous_exp.continuousOn hd hn).symm⟩

private theorem uniform_box {c d : ℝ} {f : ℝ → ℝ} (hb : 0 < β)
    (hi : IntegrableOn f (Ioc 0 β)) :
    (∫ w, c + d * f (β*w) ∂angleVolume) =
      c + d / β * ∫ t in Ioc 0 β, f t := by
  have hm := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hi
  have hj : IntervalIntegrable (fun w => f (β*w)) volume 0 1 := by
    simpa only [zero_div,div_self hb.ne'] using hm.comp_mul_left (c := β)
  have hd := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f β
  rw [smul_eq_mul,mul_zero,mul_one] at hd
  unfold angleVolume
  rw [←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_add intervalIntegrable_const (hj.const_mul d),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,←hd,smul_eq_mul]
  field_simp
  ring

include hi hg hf hb hη in
theorem plane_box_angle (x y : ℝ) :
    filletBox ν β x y =
      (diskLog (planeEntropy ν) x + diskLog (planeEntropy ν) y) / 2 +
      π / β * ((exp x+exp y) * (stripCeiling (planeEntropy ν)/2 * (β-sin β)) -
        angleWork (planeEntropy ν) (exp x) (exp y) β) := by
  have hj := angular_force_integrable hf (exp_pos x) (exp_pos y) hb
  have he := angleWork_eq (planeStripEntropy ν) hi hg hf (exp_pos x) (exp_pos y) hb hη
  simp only [filletBox,physicalAngle,loopProfile,planeForce]
  rw [uniform_box hb.1 hj,he]
  ring

end UniqueCFT.Selection.Loop
end
