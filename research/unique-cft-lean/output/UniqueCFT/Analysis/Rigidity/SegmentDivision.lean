module

public import UniqueCFT.Analysis.Rigidity.AnalyticAverage
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp

/-! A real analytic function differs from its value at a point by a
linear functional of the increment, depending analytically on the
endpoint. The integral is taken in the operator norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open MeasureTheory Filter Set Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem segment_division {g : E → F} {a : E} (hg : AnalyticAt ℝ g a) :
    ∃ G : E → E →L[ℝ] F, AnalyticAt ℝ G a ∧
      ∀ᶠ y in 𝓝 a, g y = g a + G y (y-a) := by
  let G := fun y => ∫ t in (0:ℝ)..1, fderiv ℝ g (a + t • (y-a))
  refine ⟨G,?_,?_⟩
  · let S := fun t : ℝ => t • ContinuousLinearMap.id ℝ E
    have hc : Continuous S := continuous_id.smul continuous_const
    have hb : ∀ t ∈ Icc (0:ℝ) 1, ‖S t‖ ≤ 1 := by
      intro t ht
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
      intro x
      change ‖t • x‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hf : AnalyticAt ℝ (fun x => fderiv ℝ g (a+x)) 0 :=
      hg.fderiv.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero a)
    have ha := analytic_average hf hc hb
    exact ha.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self a)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  filter_upwards [ball_mem_nhds a hr] with y hy
  let γ := fun t : ℝ => a + t • (y-a)
  have hs (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : AnalyticAt ℝ g (γ t) := by
    rw [uIcc_of_le zero_le_one] at ht
    apply h
    rw [mem_ball_iff_norm] at hy ⊢
    rw [show γ t - a = t • (y-a) from add_sub_cancel_left _ _,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy
  have hc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have ht : ContinuousOn (fun t => fderiv ℝ g (γ t)) (uIcc (0:ℝ) 1) :=
    fun t ht => ((hs t ht).fderiv.continuousAt.comp (f := γ) hc.continuousAt).continuousWithinAt
  have hd (t : ℝ) (ht' : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => g (γ s)) (fderiv ℝ g (γ t) (y-a)) t := by
    have hl : HasDerivAt γ (y-a) t := by
      simpa only [γ,id_eq,one_smul] using!
        (((hasDerivAt_id t).smul_const (y-a)).const_add a)
    exact (hs t ht').differentiableAt.hasFDerivAt.comp_hasDerivAt t hl
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ht.clm_apply continuousOn_const).intervalIntegrable
  rw [← ContinuousLinearMap.intervalIntegral_apply ht.intervalIntegrable] at hi
  have he : g y - g a = G y (y-a) := by
    simpa only [G,γ,one_smul,zero_smul,add_zero,add_sub_cancel] using hi.symm
  exact sub_eq_iff_eq_add'.mp he

end UniqueCFT.Rigidity
end
