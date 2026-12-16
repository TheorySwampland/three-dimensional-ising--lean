module

public import UniqueCFT.Selection.Kernel.Measure
public import UniqueCFT.Selection.FiniteArm.Budget

/-! Recover an ordinary real budget on the set of finite costs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Loop FiniteArm
open scoped ENNReal

variable {α B : ℝ} {g : ℝ → ℝ≥0∞}

/-- Passing to a real-valued representative loses no mass. -/
theorem timeMeasure.budget (hα : 0 < α) (hB : 0 ≤ B) (hm : Measurable g)
    (hb : (∫⁻ s, ENNReal.ofReal (timeKernel α s) * g s) ≤ ENNReal.ofReal B) :
    Budget α B (fun s => (g s).toReal) := by
  rw [← lintegral α g] at hb
  have hf := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
  refine ⟨hα, hm.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · simpa only [Weighted, zero_add] using (integrable_iff hα _).mp hi
  · rw [← timeMeasure.smooth hα]
    simp only [zero_add]
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm hf)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hB)

end UniqueCFT.Selection
end
