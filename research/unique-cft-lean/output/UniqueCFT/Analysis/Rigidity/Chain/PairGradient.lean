module

public import UniqueCFT.Analysis.Rigidity.Chain.UniformGradient
public import UniqueCFT.Analysis.Rigidity.Chain.PairDerivative
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-! A uniform gradient estimate for every functional in a bounded ball.
The reflected functional covers negative values of the pairing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Metric
open scoped Topology

theorem pair_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (K : ℝ) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 (0:E), ∀ a : E →L[ℝ] ℝ,
      ‖a‖ ≤ K → |a (f x)|^t ≤ C * (‖f x‖ + ‖a.comp (fderiv ℝ f x)‖) := by
  let g := fun z : E × (E →L[ℝ] ℝ) => z.2 (f z.1)
  obtain ⟨t,ht,C,hC,h⟩ := uniform_gradient (g := g)
    (isCompact_closedBall (0 : E →L[ℝ] ℝ) K)
    (fun a _ => pair_analytic hf a) (fun a _ => by simp [g,hz])
  refine ⟨t,ht,C,hC,?_⟩
  filter_upwards [h,hf.eventually_analyticAt] with x hx hxf
  have hh (a : E →L[ℝ] ℝ) (ha : ‖a‖ ≤ K) (hp : 0 < a (f x)) :
      (a (f x))^t ≤ C * (‖f x‖ + ‖a.comp (fderiv ℝ f x)‖) :=
    (hx a (mem_closedBall_zero_iff.mpr ha) hp).trans
      (mul_le_mul_of_nonneg_left (pair_derivative hxf.differentiableAt a) hC.le)
  intro a ha
  rcases lt_trichotomy (a (f x)) 0 with hn|hn|hn
  · rw [abs_of_neg hn]
    have hb := hh (-a) (by rwa [norm_neg]) (neg_pos.mpr hn)
    simpa only [neg_apply,ContinuousLinearMap.neg_comp,norm_neg] using hb
  · rw [hn,abs_zero,Real.zero_rpow ht.1.ne']
    positivity
  rw [abs_of_pos hn]
  exact hh a ha hn

end UniqueCFT.Rigidity.Chain
end
