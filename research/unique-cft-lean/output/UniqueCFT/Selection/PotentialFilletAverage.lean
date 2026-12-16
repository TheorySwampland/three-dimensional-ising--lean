module

public import UniqueCFT.Selection.PotentialFilletSlope
public import UniqueCFT.Selection.PotentialCoverage
import Mathlib.Tactic.Linarith

/-! Average a two-sided estimate under the work density. Existence
of the averaged free slope follows from the same lower estimate
and the one-sided straight-arm upper bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.WingMotion

open MeasureTheory Set Filter Real

variable {p B D U : ℝ} {F G H : ℝ → ℝ}

theorem average_lower (hp : 0 < p) (hp' : p < 1) (hf : Measurable F)
    (hg : IntegrableOn (fun u => workDensity p u * G u) (Ioc 0 1))
    (hh : IntegrableOn (fun u => workDensity p u * H u) (Ioc 0 1))
    (h : ∀ u ∈ Ioc 0 1, G u - B - D * H u ≤ F u ∧ F u ≤ U) :
    IntegrableOn (fun u => workDensity p u * F u) (Ioc 0 1) ∧
    (∫ u in Ioc 0 1, workDensity p u * G u) - B -
      D * (∫ u in Ioc 0 1, workDensity p u * H u) ≤ ∫ u in Ioc 0 1, workDensity p u * F u := by
  have hw : Integrable (workDensity p) (volume.restrict (Ioc (0:ℝ) 1)) := workDensity.finite hp
  have hl := (Integrable.sub' hg (hw.mul_const B)).sub' (Integrable.const_mul hh D)
  have hu := hw.mul_const U
  have hm := (workDensity.measurable p).mul hf
  have hv : ∀ᵐ u ∂volume.restrict (Ioc (0:ℝ) 1),
      workDensity p u * G u - workDensity p u * B - D * (workDensity p u * H u) ≤
      workDensity p u * F u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u he
    have hx := mul_le_mul_of_nonneg_left (h u he).1 (workDensity.dominates hp hp' he.1.le).1
    linarith only [hx]
  have ht := between_integrable hl hu hm hv (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u he
    exact mul_le_mul_of_nonneg_left (h u he).2 (workDensity.dominates hp hp' he.1.le).1)
  refine ⟨ht,?_⟩
  have ha := integral_mono_ae hl ht hv
  rw [integral_sub (Integrable.sub' hg (hw.mul_const B)) (Integrable.const_mul hh D),
    integral_sub hg (hw.mul_const B), integral_mul_const,workDensity.total hp,one_mul,
    integral_const_mul] at ha
  exact ha

end UniqueCFT.Selection.WingMotion
end
