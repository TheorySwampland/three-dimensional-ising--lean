module

public import UniqueCFT.Lattice.Loop.ForceShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact uniform-angle radial increment. The disk perimeter
subtraction cancels the horizontal force of the isolated shoulder
before any estimate or smoothing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real QFTModel.Ising3D Entropy.Sweep
open Entropy.Sweep.Shoulder Entropy.Sweep.Shoulder.Fillet WingMotion

variable {ν : CriticalState} {β η F a b : ℝ}

private theorem half_angle (hb : β ∈ Ioc 0 (1/2:ℝ)) :
    sin β + tan (β/2) * (1-cos β) = 2*tan (β/2) := by
  rw [cos_half_ratio hb,sin_eq_two_mul_tan_half_div_one_add_tan_half_sq]
  field_simp
  ring

private theorem disk_gap_rate (ν : CriticalState) (x : ℝ) :
    straightLog (planeEntropy ν) x - pairLog (planeEntropy ν) x =
      2 * (exp x ^ 2 * rootMean (planeEntropy ν) (exp x) -
        exp x * (stripCeiling (planeEntropy ν) / 2)) := by
  unfold straightLog pairLog contactRate stripGap
  ring

theorem plane_fillet_slope (hi : UnitForce (planeEntropy ν) η)
    (hg : Balance (planeEntropy ν) η)
    (hb : β ∈ Ioc 0 η) (hη : η ≤ 1/2) (x y : ℝ) :
    filletSlope ν β x y =
      π/2 * (straightLog (planeEntropy ν) x - pairLog (planeEntropy ν) x) +
      π/β * (exp x * (stripCeiling (planeEntropy ν)/2 * (β-sin β)) -
        radiusRate (planeEntropy ν) (exp y) β (exp x) * exp x) := by
  let S := planeEntropy ν
  have ha : β ∈ Ioc 0 (1/2:ℝ) := ⟨hb.1,hb.2.trans hη⟩
  obtain ⟨hm,ht,_⟩ := hi (exp x) (exp_pos _) β hb
  have hj := (hi.joint (planeStripEntropy ν) hg (exp_pos x) (exp_pos y) hb).1
  have hw : radiusRate S (exp y) β (exp x) * exp x =
      exp x * tan (β/2) * (stripCeiling S / 2 * (1-cos β)) -
        exp x^2 * (2*tan (β/2)-β) * rootMean S (exp x) +
        deficit S (exp x) β/2 - β*payment S (exp x) (exp y) β :=
    (mul_comm _ _).trans (radius_decomposition (planeStripEntropy ν) (exp_pos x) ha hm hj ht)
  have hd := eq_sub_of_add_eq (half_angle ha)
  simp only [S] at hw
  rw [filletSlope,freeSlope,tangentFactor,filletPay,hw,disk_gap_rate,hd]
  have := hb.1
  field_simp
  ring

theorem plane_filletVariation (hi : UnitForce (planeEntropy ν) η)
    (hg : Balance (planeEntropy ν) η) (hf : ForceControl (planeForce ν) η F)
    (hη : η ≤ 1/2) : FilletVariation ν η := by
  intro β hb a b y hab
  let S := planeEntropy ν
  let Q := stripCeiling S / 2 * (β - sin β)
  let P := fun x => straightLog S x - pairLog S x
  let V := fun x => radiusRate S (exp y) β (exp x) * exp x
  have hd : IntegrableOn P (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (((planeStripEntropy ν).integrable_straight a b).sub
        ((pair_continuous (planeStripEntropy ν)).intervalIntegrable _ _))
  have he : IntegrableOn exp (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (continuous_exp.intervalIntegrable _ _)
  obtain ⟨hv,hh⟩ := plane_angle_log hi hg hf hb hη hab y
  have hz : IntegrableOn (fun x => exp x * Q - V x) (Ioc a b) := (he.mul_const Q).sub hv
  have hp : (fun x => filletSlope ν β x y) =
      fun x => π/2 * P x + π/β * (exp x * Q - V x) :=
    funext fun x => plane_fillet_slope hi hg hb hη x y
  rw [hp]
  refine ⟨(hd.const_mul _).add (hz.const_mul _),?_⟩
  have hu : π * (∫ x in Ioc a b, P x) = diskLog S b - diskLog S a := by
    rw [←intervalIntegral.integral_of_le hab]
    exact disk_balance (planeStripEntropy ν) _ _
  have he' : (∫ x in Ioc a b, exp x) = exp b - exp a := by
    rw [←intervalIntegral.integral_of_le hab,integral_exp]
  have hw : (∫ x in Ioc a b, V x) =
      angleWork S (exp b) (exp y) β - angleWork S (exp a) (exp y) β := hh.symm
  have hv' : IntegrableOn V (Ioc a b) := hv
  rw [integral_add (hd.const_mul _) (hz.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub (he.mul_const Q) hv',integral_mul_const,he',hw,
    plane_box_angle hi hg hf hb hη,plane_box_angle hi hg hf hb hη]
  unfold Q S at *
  linarith only [hu]

end UniqueCFT.Selection.Loop
end
