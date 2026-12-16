module

public import UniqueCFT.Analysis.Normal.Bound
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Positivity

/-! The symmetric Taylor coefficients computed by differentiation
recover the given analytic function on any smaller ball guaranteed
by their geometric bound. The identity principle removes any
dependence on a chosen local convergence radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Set Filter Metric
open scoped Topology NNReal ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : E} {r C M : ℝ} {f : E → F} {ρ : ℝ≥0}

theorem radius_bound {p : FormalMultilinearSeries ℂ E F}
    (hM : 0 ≤ M) (hc : 0 ≤ C) (hr : C*ρ ≤ 1) (hp : ∀ n, ‖p n‖ ≤ C^n * M) :
    (ρ : ℝ≥0∞) ≤ p.radius := by
  apply p.le_radius_of_bound M
  intro n
  refine (mul_le_mul_of_nonneg_right (hp n) (by positivity : 0 ≤ (ρ:ℝ)^n)).trans ?_
  rw [mul_right_comm,← mul_pow]
  exact mul_le_of_le_one_left hM (pow_le_one₀ (by positivity) hr)

variable [CompleteSpace F]

theorem coefficient_sum (hr : 0 < r) (hd : AnalyticOnNhd ℂ f (ball x r))
    (hρ : 0 < ρ) (hs : (ρ:ℝ) ≤ r) (hp : (ρ:ℝ≥0∞) ≤ (coefficients f x).radius)
    {y : E} (hy : y ∈ ball (0:E) ρ) :
    (coefficients f x).sum y = f (x+y) := by
  let p := coefficients f x
  have ht : ball (0:E) ρ ⊆ eball 0 p.radius := by
    rw [← eball_coe]
    exact eball_subset_eball hp
  have hb : AnalyticOnNhd ℂ p.sum (ball (0:E) ρ) :=
    (p.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr hρ).trans_le hp)).analyticOnNhd.mono ht
  have hg : AnalyticOnNhd ℂ (fun u => f (x+u)) (ball (0:E) ρ) := by
    intro u hu
    have hm : x+u ∈ ball x r := by
      rw [mem_ball_iff_norm,add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hu).trans_le hs
    exact (hd _ hm).fun_comp (analyticAt_const.add analyticAt_id)
  have he : p.sum =ᶠ[𝓝 0] fun u => f (x+u) := by
    obtain ⟨q,R,hq⟩ := hd x (mem_ball_self hr)
    filter_upwards [eball_mem_nhds (0:E) hq.r_pos] with u hu
    exact (hq.hasSum_iteratedFDeriv hu).tsum_eq
  let := NormedSpace.restrictScalars ℝ ℂ E
  exact hb.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_ball (0:E) (ρ:ℝ)).isPreconnected (mem_ball_self (by exact_mod_cast hρ)) he hy

end UniqueCFT.NormalFamily
end
