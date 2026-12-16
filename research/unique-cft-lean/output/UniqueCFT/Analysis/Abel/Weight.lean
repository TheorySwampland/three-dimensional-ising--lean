module

public import UniqueCFT.Analysis.Abel.Kernel
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The kernel pairing left after taking the two rectangular differences.
Its primitive is bounded and continuous at the singular endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Abel

open MeasureTheory Filter Set Real
open scoped Topology

variable {d u : ℝ}

private theorem weight_deriv (hd : 0 < d) (hu : 0 < u) :
    HasDerivAt (fun t => 2 / d * √(t / (d + t)))
      (kernel u / ((d + u) * √(d + u))) u := by
  have hv := add_pos hd hu
  have hf := (hasDerivAt_id' u).div ((hasDerivAt_id' u).const_add d) hv.ne'
  convert (hf.sqrt (div_pos hu hv).ne').const_mul (2 / d) using 1
  rw [kernel, Pi.div_apply, sqrt_div hu.le]
  have ha := sqrt_pos.mpr hv
  have hb := sqrt_pos.mpr hu
  field_simp
  nlinarith [sq_sqrt hv.le]

private theorem weight_limit (hd : 0 < d) :
    Tendsto (fun t : ℝ => 2 / d * √(t / (d + t))) atTop (𝓝 (2 / d)) := by
  have ht : Tendsto (fun t : ℝ => d + t) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hd.le) tendsto_id
  have hf : Tendsto (fun t : ℝ => t / (d + t)) atTop (𝓝 1) := by
    have hg : Tendsto (fun t : ℝ => 1 - d / (d + t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ht)
    rw [sub_zero] at hg
    refine hg.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have := add_pos hd ht
    field_simp
    ring
  simpa only [sqrt_one, mul_one] using hf.sqrt.const_mul (2 / d)

/-- The shifted inverse three-halves weight pairs exactly with the
half-order kernel, including absolute convergence. -/
theorem kernel_weight_integral (hd : 0 < d) :
    Integrable (fun u => kernel u / ((d + u) * √(d + u))) ∧
    (∫ u, kernel u / ((d + u) * √(d + u))) = 2 / d := by
  let g := fun t => 2 / d * √(t / (d + t))
  let f := fun u => kernel u / ((d + u) * √(d + u))
  have hc : ContinuousWithinAt g (Ici 0) 0 := by
    unfold g
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have he (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : HasDerivAt g (f u) u := weight_deriv hd hu
  have hp (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ f u := by
    have : 0 < u := hu
    unfold f kernel
    positivity
  have hn (u : ℝ) (hu : u ∉ Ioi (0 : ℝ)) : f u = 0 := by
    simp only [f, kernel_zero (not_lt.mp hu), zero_div]
  have hs : Function.support f ⊆ Ioi 0 :=
    fun u hu => by_contra fun h => hu (hn u h)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hs).mp
    (integrableOn_Ioi_deriv_of_nonneg hc he hp (weight_limit hd)), ?_⟩
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg hc he hp (weight_limit hd)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hn] at hi
  simpa only [g, zero_div, sqrt_zero, mul_zero, sub_zero] using hi

end UniqueCFT.Abel
end
