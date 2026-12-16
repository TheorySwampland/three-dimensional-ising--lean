module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The logarithm as the integral of a difference of scalar resolvents.
For either ordering of the two parameters the difference has fixed sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open MeasureTheory Set Filter
open scoped Topology

variable {a : ℝ}

private theorem log_sub_deriv (ha : 0 < a) (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivAt (fun x => Real.log (a + x) - Real.log (1 + x))
      (1 / (a + t) - 1 / (1 + t)) t := by
  change 0 ≤ t at ht
  exact (((hasDerivAt_id' t).const_add a).log (by positivity)).sub
    (((hasDerivAt_id' t).const_add 1).log (by positivity))

private theorem log_sub_limit (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.log (a + t) - Real.log (1 + t)) atTop (𝓝 0) := by
  have hr : Tendsto (fun t : ℝ => (a + t) / (1 + t)) atTop (𝓝 1) := by
    have hz : Tendsto (fun t : ℝ => (a - 1) / (1 + t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    have h := hz.const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp
    ring
  have h := hr.log one_ne_zero
  rw [Real.log_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact Real.log_div (by positivity) (by positivity)

theorem integrableOn_sub (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => 1 / (a + t) - 1 / (1 + t)) (Ioi 0) := by
  rcases le_total a 1 with h | h
  · apply integrableOn_Ioi_deriv_of_nonneg' (log_sub_deriv ha) _ (log_sub_limit ha)
    intro t ht
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (add_pos ha ht) (add_le_add_left h t))
  · apply integrableOn_Ioi_deriv_of_nonpos' (log_sub_deriv ha) _ (log_sub_limit ha)
    intro t ht
    exact sub_nonpos.mpr (one_div_le_one_div_of_le (add_pos one_pos ht) (add_le_add_left h t))

theorem integral_sub (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), 1 / (a + t) - 1 / (1 + t)) = -Real.log a := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (log_sub_deriv ha)
    (integrableOn_sub ha) (log_sub_limit ha)]
  simp

end UniqueCFT.Entropy.Kosaki
end
