module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Definition
import UniqueCFT.Lattice.Even.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common integrable majorant for the locally subtracted two-point
function. The inverse square is local to the origin, and the inverse
fourth power controls the unbounded tail in three dimensions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance

open MeasureTheory QFTInfra.Foundation

/-- A single function for the small- and large-distance estimates. -/
def majorant (x : Point 2) : ℝ :=
  (Metric.closedBall (0 : Point 2) 1).indicator (fun y => (‖y‖ ^ 2)⁻¹) x +
    32 * ((1 + ‖x‖) ^ 4)⁻¹

theorem integrable_majorant : Integrable majorant volume := by
  have hi : Integrable ((Metric.closedBall (0 : Point 2) 1).indicator
      (fun y => (‖y‖ ^ 2)⁻¹)) volume := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    change Integrable (fun y : Point 2 => (‖y‖ ^ 2)⁻¹) (UniqueCFT.Sampling.localVolume 1)
    simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat] using
      UniqueCFT.Sampling.integrable_norm_rpow (show (2 : ℝ) < 3 by norm_num) 1
  have hd : (Module.finrank ℝ (Point 2) : ℝ) < 4 := by
    change (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) < 4
    norm_num
  have ho : Integrable (fun x : Point 2 => ((1 + ‖x‖) ^ 4)⁻¹) volume := by
    have he (x : Point 2) : (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
    simpa only [he] using (integrable_one_add_norm (μ := volume) hd)
  exact hi.add (ho.const_mul 32)

/-- The denominator scale may exceed both the sampled radius and the
distance of the integration point from the origin. -/
theorem le_majorant {x : Point 2} (hx : x ≠ 0) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hxt : ‖x‖ ≤ t) :
    min (s ^ 4) (1 + s ^ 2) / t ^ 6 ≤ majorant x := by
  have hp := norm_pos_iff.mpr hx
  have ht := hp.trans_le hxt
  unfold majorant
  rcases le_total ‖x‖ 1 with h | h
  · rw [Set.indicator_of_mem (Metric.mem_closedBall.mpr ((dist_zero_right x).trans_le h))]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ t ^ 4 / t ^ 6 := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans (pow_le_pow_left₀ hs hst _)) (by positivity)
      _ = (t ^ 2)⁻¹ := by field_simp
      _ ≤ (‖x‖ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le hxt _)
  refine le_trans ?_ (le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => by positivity) _))
  have h₂ : 1 + s ^ 2 ≤ 2 * t ^ 2 := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ (h.trans hxt)) (pow_le_pow_left₀ hs hst _)
  have h₃ : 1 + ‖x‖ ≤ 2 * t := by linarith only [h, hxt]
  calc
    _ ≤ 2 * t ^ 2 / t ^ 6 := div_le_div_of_nonneg_right
      ((min_le_right _ _).trans h₂) (by positivity)
    _ = 32 * ((2 * t) ^ 4)⁻¹ := by field_simp; ring
    _ ≤ 32 * ((1 + ‖x‖) ^ 4)⁻¹ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h₃ _)) (by positivity)

end StressTensor.IsingIII.Covariance
end
