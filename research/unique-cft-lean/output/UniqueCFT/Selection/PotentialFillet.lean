module

public import UniqueCFT.Entropy.Loop.ForceDeficit
public import UniqueCFT.Entropy.Repair.Isolated
public import UniqueCFT.Selection.PotentialSectorArc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the radial variation the disk term and the straight arm
must be compared before approximating the tangent coefficient.
Only the strip gap is multiplied by a small relative error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.WingMotion

open Entropy Entropy.Sweep Entropy.Sweep.Shoulder MeasureTheory Real Set

def tangentFactor (β : ℝ) := 2 * tan (β / 2) / β

def freeSlope (S : Finset Site → ℝ) (β t : ℝ) :=
  tangentFactor β * (straightLog S t - pairLog S t) - deficit S (exp t) β / β

variable {S : Finset Site → ℝ} {M β t : ℝ}

theorem tangentFactor_bounds (hb : β ∈ Ioc 0 1) :
    1 ≤ tangentFactor β ∧ tangentFactor β ≤ 1 + β := by
  have hp : β / 2 < π/2 := by linarith only [hb.2,pi_gt_three]
  have hh := half_pos hb.1
  have hc : 1 - β/2 ≤ cos (β/2) := by
    have he : 2 / π ≤ 1 := (div_le_one pi_pos).mpr (by linarith only [pi_gt_three])
    have hl := Real.mul_le_sin (sub_nonneg.mpr hp.le) (sub_le_self _ hh.le)
    rw [sin_pi_div_two_sub, mul_sub, div_mul_div_cancel₀ pi_pos.ne',
      div_self two_ne_zero] at hl
    exact (sub_le_sub_left (mul_le_of_le_one_left hh.le he) _).trans hl
  have hc' : 0 < cos (β/2) := (by linarith only [hb.2] : 0 < 1-β/2).trans_le hc
  unfold tangentFactor
  rw [one_le_div hb.1, div_le_iff₀ hb.1]
  refine ⟨by linarith only [le_tan hh.le hp],?_⟩
  rw [tan_eq_sin_div_cos,←mul_div_assoc,div_le_iff₀ hc']
  have hx : 1 ≤ (1+β) * cos (β/2) := by
    have hn := hb.1
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+β by positivity),
      mul_le_mul_of_nonneg_left hb.2 hn.le]
  linarith only [sin_le hh.le,mul_le_mul_of_nonneg_right hx hb.1.le]

theorem straight_split (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hb : β ∈ Ioo 0 π) (t : ℝ) :
    straightLog S t = 2 * (∫ θ in Ioc 0 (β/2), Inner.fullCharge S (exp t) θ) +
      ∫ θ in Ioo (β/2) (π/2), Inner.fullProfile S (exp t) θ := by
  have hh := (half_pos hb.1).le
  have hp : β/2 ≤ π/2 := by linarith only [hb.2]
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mpr
    ((charge_integrable h (exp t) (β/2)).const_mul 2)
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mpr
    (((charge_integrable h (exp t) (π/2)).mono_set (Ioc_subset_Ioc_left hh)).const_mul 2)
  rw [straightLog,←Inner.fullProfile_mass h hf (exp_pos _), ←integral_const_mul,
    ←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le pi_div_two_pos.le,←intervalIntegral.integral_of_le hh,
    ←intervalIntegral.integral_of_le hp]
  exact (intervalIntegral.integral_add_adjacent_intervals h₁ h₂).symm

theorem freeSlope_lower (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hb : β ∈ Ioc 0 1) (hx : 0 ≤ pairLog S t) :
    sweepError S (exp t) β - β * pairLog S t - 4 * soloError S (exp t) β ≤
      freeSlope S β t := by
  have hp : β ∈ Ioo 0 π := ⟨hb.1,by linarith only [hb.2,pi_gt_three]⟩
  have hd := deficit_upper h hf he (exp_pos t) hp
  have hd' : deficit S (exp t) β / β ≤ 2 * tangentFactor β *
      (∫ θ in Ioc 0 (β/2), arc S (exp t) β θ) := by
    refine (div_le_div_of_nonneg_right hd hb.1.le).trans_eq ?_
    unfold tangentFactor arc
    ring
  have hu : soloError S (exp t) β = (∫ θ in Ioc 0 (β/2), arc S (exp t) β θ) -
      ∫ θ in Ioc 0 (β/2), Inner.fullCharge S (exp t) θ :=
    integral_sub (arc_integrable h _ _ (half_pos hb.1).le) (charge_integrable h _ _)
  have hn := soloError_nonneg h hf he (exp_pos t) hp.1 hp.2
  have hs : 0 ≤ ∫ θ in Ioo (β/2) (π/2), Inner.fullProfile S (exp t) θ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact mul_nonneg two_pos.le (charge_nonneg h (exp_pos _)
      ⟨(half_pos hb.1).trans hθ.1,hθ.2.trans (half_lt_self pi_pos)⟩)
  obtain ⟨hl,hr⟩ := tangentFactor_bounds hb
  have h₂ := hr.trans (show 1+β ≤ 2 by linarith only [hb.2])
  rw [freeSlope, straight_split h hf hp,sweepError,log_exp]
  linarith only [hd',congrArg (fun x => tangentFactor β * x) hu,
    mul_le_mul_of_nonneg_right hl hs,mul_le_mul_of_nonneg_right hr hx,
    mul_le_mul_of_nonneg_right h₂ hn]

end UniqueCFT.Selection.WingMotion
end
