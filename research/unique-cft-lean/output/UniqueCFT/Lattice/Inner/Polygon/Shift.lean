module

public import UniqueCFT.Lattice.Inner.Polygon.Comparison
public import UniqueCFT.Entropy.Inner.Polygon.Square
public import UniqueCFT.Selection.Loop.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize both straight-arm terms at the unit relative length.
A bounded change of radius contributes only its exponential-kernel
shift factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

open UniqueCFT.Entropy.Sweep.Inner.Polygon

namespace PolygonLabel

/-- The unit secant at a scaled radius in logarithmic time. -/
def shiftedArm (ν : CriticalState) (w t : ℝ) := latticeSecant ν 1 (t + log w)

variable {ν : CriticalState} {α u w v : ℝ}

theorem shiftedArm_weighted (ν : CriticalState) (hα : 0 < α) (w t : ℝ) :
    Weighted α (shiftedArm ν w) t := by
  simpa only [Weighted,shiftedArm,add_right_comm t (log w)] using
    latticeSecant.weighted ν hα zero_lt_one (t + log w)

theorem log_abs_le (hu : 1 ≤ u) (hw : w ∈ Icc (u/100) (2*u)) :
    |log w| ≤ log 100 + log u := by
  have hu' := zero_lt_one.trans_le hu
  have hx : 0 < u/100 := by positivity
  have he := log_le_log hx hw.1
  have hh := log_le_log (hx.trans_le hw.1)
    (hw.2.trans (show 2*u ≤ 100*u by linarith only [hu]))
  rw [log_div hu'.ne' (by norm_num)] at he
  rw [log_mul (by norm_num : (100:ℝ) ≠ 0) hu'.ne'] at hh
  exact abs_le.mpr ⟨by linarith only [he,log_nonneg hu],hh⟩

theorem shiftedArm_smooth (ν : CriticalState) (hα : 0 < α)
    (hu : 1 ≤ u) (hw : w ∈ Icc (u/100) (2*u)) (t : ℝ) :
    smooth α (shiftedArm ν w) t ≤ 100^α * u^α * armReading ν α 1 t := by
  have he := (latticeSecant.weighted ν hα zero_lt_one t).shift_le hα
    (latticeSecant.measurable ν zero_le_one) (fun t => (latticeSecant.bounds ν zero_lt_one t).1)
    (log_abs_le hu hw)
  rw [mul_add,exp_add,mul_comm α (log 100),mul_comm α (log u),
    ← rpow_def_of_pos (by norm_num : (0:ℝ) < 100),
    ← rpow_def_of_pos (zero_lt_one.trans_le hu)] at he
  simpa only [shiftedArm,armReading,smooth,add_right_comm t (log w)] using he

theorem excess_le_shiftedArm (ν : CriticalState) (hw : 0 < w) (hv : 1 ≤ v) (s : ℝ) :
    excess (planeEntropy ν) (w * exp s) (v * (w * exp s)) ≤ v * shiftedArm ν w s := by
  have h := planeStripEntropy ν
  have hp := mul_pos hw (exp_pos s)
  have he := le_mul_of_one_le_left hp.le hv
  have hh := ratio_antitone (excess_concave h.submod h.translate h.nonneg (w * exp s))
    (excess_nonneg h.submod h.translate h.nonneg _ le_rfl) hp (hp.trans_le he) he
  rw [div_le_div_iff₀ (hp.trans_le he) hp] at hh
  rw [shiftedArm,latticeSecant,exp_add,exp_log hw,one_mul,div_one,mul_comm (exp s) w]
  exact le_of_mul_le_mul_right (hh.trans_eq (by ring)) hp

end PolygonLabel

end UniqueCFT.Selection.FiniteArm
end
