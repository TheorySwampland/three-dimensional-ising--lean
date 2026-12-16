module

public import UniqueCFT.Selection.Kernel.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! A bounded translated observable can be identified on a single
sequence of times by pointwise limits of its translates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.timeMeasure

open Loop MeasureTheory Filter
open scoped Topology ENNReal

variable {α K : ℝ} {t : ℕ → ℝ} {f g : ℝ → ℝ}

theorem smooth_limit (hα : 0 < α) (hf : Measurable f)
    (hb : ∀ s, 0 ≤ f s ∧ f s ≤ K)
    (ht : ∀ s, Tendsto (fun n => f (t n + s)) atTop (𝓝 (g s))) :
    Tendsto (ENNReal.ofReal ∘ Loop.smooth α f ∘ t) atTop
      (𝓝 (∫⁻ s, ENNReal.ofReal (timeKernel α s) * ENNReal.ofReal (g s))) := by
  let := probability hα
  let F (n : ℕ) (s : ℝ) := f (t n + s)
  have hm (n : ℕ) : Measurable (F n) := hf.comp (measurable_const.add measurable_id)
  have hi (n : ℕ) : Integrable (F n) (timeMeasure α) :=
    (integrable_const K).mono' (hm n).aestronglyMeasurable
      (.of_forall fun s => (Real.norm_of_nonneg (hb _).1).le.trans (hb _).2)
  have he (n : ℕ) : ENNReal.ofReal (Loop.smooth α f (t n)) =
      ∫⁻ s, ENNReal.ofReal (F n s) ∂timeMeasure α := by
    rw [← smooth hα]
    exact ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun _ => (hb _).1)
  rw [← lintegral α (fun s => ENNReal.ofReal (g s))]
  simp only [Function.comp_def, he]
  apply tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal K)
  · exact fun n => (hm n).ennreal_ofReal
  · exact fun _ => .of_forall fun _ => ENNReal.ofReal_le_ofReal (hb _).2
  · simp
  · exact .of_forall fun s => ENNReal.tendsto_ofReal (ht s)

end UniqueCFT.Selection.timeMeasure
end
