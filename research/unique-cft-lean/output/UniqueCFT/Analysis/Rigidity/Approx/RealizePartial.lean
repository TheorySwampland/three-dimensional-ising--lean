module

public import UniqueCFT.Analysis.Rigidity.Approx.RealizeAxis
public import UniqueCFT.Analysis.Rigidity.Approx.Realize
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Convex.Topology

/-! The derivative of a realized series in a coordinate direction is
the realization of its formal derivative. Convergence on the smaller
ball gives a uniform bound for termwise differentiation on each line. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Set Metric Filter
open scoped Topology

variable {σ : Type} [Fintype σ] [DecidableEq σ] {f g : MvPowerSeries σ ℂ} {x : σ → ℝ}

namespace Axis

theorem line_derivative (i : σ) (x : σ → ℝ) :
    HasDerivAt (line i x) (Pi.single i (1:ℝ)) 0 := by
  simpa only [one_smul] using!
    (((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i (1:ℝ))).const_add x)

theorem analytic_line (i : σ) (h : Conv f) :
    ∀ᶠ x : σ → ℝ in 𝓝 0, HasDerivAt (eval f ∘ line i x) (eval (MvPowerSeries.pderiv i f) x) 0 := by
  obtain ⟨r,hr,C,hb⟩ := h.pderiv i
  have ha : ∀ᶠ x : σ → ℝ in 𝓝 0, ‖x‖ ≤ r ∧ Summable (fun d => term f d x) := by
    filter_upwards [closedBall_mem_nhds (0:σ → ℝ) hr,h.hasSum] with x hx hs
    exact ⟨by simpa [mem_closedBall] using hx,hs.summable⟩
  filter_upwards [eventually_eventually_nhds.mpr ha] with x hx
  have ht : Tendsto (line i x) (𝓝 0) (𝓝 x) :=
    by simpa only [line_zero] using (line_derivative i x).continuousAt.tendsto
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hx)
  have h₀ : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hn (d : σ →₀ ℕ) (t : ℝ) (hy : t ∈ Ioo (-δ) δ) :
      ‖term (MvPowerSeries.pderiv i f) d (line i x t)‖ ≤ ‖coeff d (MvPowerSeries.pderiv i f)‖ * r^d.degree := by
    rw [term,norm_mul]
    exact mul_le_mul_of_nonneg_left (monomial_le (hδ' (show dist t 0 < δ by
      rw [Real.dist_eq,sub_zero]; exact abs_lt.mpr hy)).1 d) (norm_nonneg _)
  have hs : Summable (fun d => difference f i x d 0) := by
    simp only [difference,line_zero,sub_self]
    exact summable_zero
  have he := hasDerivAt_tsum_of_isPreconnected (g := difference f i x)
    (g' := fun d t => term (MvPowerSeries.pderiv i f) d (line i x t))
    (hb.summable hr.le) isOpen_Ioo isPreconnected_Ioo
    (fun d t _ => derivative f i x d t) hn h₀ hs h₀
  simp only [line_zero] at he
  apply (he.add_const (eval f x)).congr_of_eventuallyEq
  filter_upwards [ht.eventually hx] with t ht'
  rw [sum_difference f i x t hx.self_of_nhds.2 ht'.2,sub_add_cancel]
  rfl

end Axis

theorem Conv.eval_pderiv (h : Conv f) (i : σ) :
    ∀ᶠ x : σ → ℝ in 𝓝 0, eval (MvPowerSeries.pderiv i f) x = fderiv ℝ (eval f) x (Pi.single i 1) := by
  filter_upwards [Axis.analytic_line i h,h.analytic.eventually_analyticAt] with x hd ha
  exact hd.unique (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (Axis.line_derivative i x) (Axis.line_zero i x).symm)

omit [DecidableEq σ] in
theorem Conv.pderiv_congr (h : Conv f) (k : Conv g) (he : eval f =ᶠ[𝓝 0] eval g) (i : σ) :
    eval (MvPowerSeries.pderiv i f) =ᶠ[𝓝 0] eval (MvPowerSeries.pderiv i g) := by
  classical
  filter_upwards [h.eval_pderiv i,k.eval_pderiv i,he.fderiv (𝕜 := ℝ)] with x hx hy hz
  rw [hx,hy,hz]

end UniqueCFT.Rigidity.Approx
end
