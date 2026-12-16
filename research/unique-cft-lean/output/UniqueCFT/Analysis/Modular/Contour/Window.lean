module

public import UniqueCFT.Analysis.Modular.Contour.WindowBasic
public import UniqueCFT.Analysis.Modular.Contour.Integral
public import UniqueCFT.Analysis.Modular.Gaussian.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Bochner integration lifts the scalar contour identity to a multiplier
identity on the compact interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open MeasureTheory Filter

theorem integrable_windowMap (z : ℂ) :
    Integrable (fun u => Contour.weight z u • windowMap u) := by
  refine (Contour.weight_integrable z).norm.mono'
    ((Contour.continuous_weight z).smul continuous_windowMap).aestronglyMeasurable ?_
  refine Eventually.of_forall fun u => ?_
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_windowMap_le u)

theorem integral_windowMap (z : ℂ) :
    (∫ u, Contour.weight z u • windowMap u) = waveMap z := by
  ext s
  rw [ContinuousMap.integral_apply (integrable_windowMap z), waveMap_apply, wave,
    ← Contour.integral_weight, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [ContinuousMap.smul_apply, smul_eq_mul, windowMap_apply, windowValue_eq u s.property,
    Complex.ofReal_mul, mul_left_comm]

end UniqueCFT.Modular
end
