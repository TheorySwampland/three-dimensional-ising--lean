module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common radius for the derivative and the logarithmic size
estimates. Nonnegativity of the analytic observable forces its
first derivative to vanish at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radius {F : E → ℝ} [FiniteDimensional ℝ E]
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x,0 ≤ F x)
    {C q δ ε η : ℝ} (hC : 1 ≤ C) (hq : q ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ δ)
    (he : 0 < ε) (hη : 0 < η) :
    ∃ R₀ > (0:ℝ), ∀ R ∈ Ioc (0:ℝ) R₀, 1 ≤ -Real.log R ∧
      2*(C+2*δ/(1-q)/q) ≤ -Real.log R ∧ 2*δ/(1-q) ≤ ε/2*(-Real.log R) ∧
      ((-Real.log R)+2*δ/(1-q))*R ≤ η ∧ 2*δ/(1-q) < -Real.log R ∧
      (∀ x ∈ closedBall (0:E) R,F x ≤ R ∧ ‖fderiv ℝ F x‖ ≤ 1) ∧
      (∀ x ∈ closedBall (0:E) R,∀ y ∈ closedBall (0:E) R,|F y-F x| ≤ ‖y-x‖) := by
  have hmin : IsLocalMin F 0 := Eventually.of_forall fun x => hz.trans_le (hn x)
  have hder : ∀ᶠ x in 𝓝 (0:E), ‖fderiv ℝ F x‖ ≤ 1 :=
    hF.fderiv.continuousAt.norm.tendsto.eventually_le_const (by rw [hmin.fderiv_eq_zero,norm_zero]
                                                                exact zero_lt_one)
  obtain ⟨s,hs,hh⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hF.eventually_analyticAt.and hder)
  let M := 2*δ/(1-q)
  have hM : 0 ≤ M := div_nonneg (mul_nonneg zero_le_two hd) (sub_nonneg.mpr hq.2.le)
  have hq' : 0 ≤ M/q := div_nonneg hM hq.1.le
  have ht : Tendsto (fun r => -Real.log r) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  have hc : Continuous (fun r : ℝ => (-Real.log r+M)*r) := by
    simp_rw [add_mul,neg_mul,mul_comm (Real.log _)]
    exact Real.continuous_mul_log.neg.add (continuous_const.mul continuous_id')
  apply (nhdsGT_basis_Ioc (0:ℝ)).eventually_iff.mp
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(C+M/q))),
    ht.eventually (eventually_ge_atTop (M/(ε/2))),ht.eventually (eventually_gt_atTop M),
    hc.continuousAt.continuousWithinAt.tendsto.eventually_le_const
      (show (-Real.log 0+M)*0 < η by simpa using hη),Ioc_mem_nhdsGT hs] with R h₁ h₂ h₃ h₄ hR
  have hsub := closedBall_subset_closedBall (x := (0:E)) hR.2
  have hbound (x : E) (hx : x ∈ closedBall (0:E) R) := (hh (hsub hx)).2
  have hlip (x : E) (hx : x ∈ closedBall (0:E) R) (y : E) (hy : y ∈ closedBall (0:E) R) :
      |F y-F x| ≤ ‖y-x‖ := by
    simpa only [Real.norm_eq_abs,one_mul] using
      (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
        (fun z h => (hh (hsub h)).1.differentiableAt) hbound hx hy
  change 2*(C+M/q) ≤ -Real.log R at h₁
  refine ⟨by linarith only [h₁,hC,hq'],h₁,(div_le_iff₀' (half_pos he)).mp h₂,h₄,h₃,
    fun x hx => ⟨?_,hbound _ hx⟩,hlip⟩
  have hf := hlip 0 (mem_closedBall_self hR.1.le) x hx
  rw [hz,sub_zero,sub_zero,abs_of_nonneg (hn x)] at hf
  exact hf.trans (mem_closedBall_zero_iff.mp hx)

end UniqueCFT.Rigidity.Velocity.Pass
end
