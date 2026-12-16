module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveVectorTerminal
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Positivity

/-! The squared vector residual is an analytic scalar observable.
A common ball controls its square root and the derivative of the
underlying map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E}

theorem square_data (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) :
    AnalyticAt ℝ (fun x => ‖f x‖^2) 0 ∧
      ∃ B > (0:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall 0 R,
        DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ 1 ∧ ‖fderiv ℝ f x‖ ≤ B := by
  let I : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hi : (fun x => ‖f x‖^2) = fun x => I (f x) (f x) :=
    funext fun x => (real_inner_self_eq_norm_sq (f x)).symm
  have hb : ∀ᶠ x in 𝓝 (0:E), ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f 0‖ + 1 :=
    hf.fderiv.continuousAt.norm.tendsto.eventually_le_const (lt_add_one _)
  have hv : ∀ᶠ x in 𝓝 (0:E), ‖f x‖ ≤ 1 :=
    hf.continuousAt.norm.tendsto.eventually_le_const (by rw [hz,norm_zero]; exact zero_lt_one)
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hf.eventually_analyticAt.and (hv.and hb))
  refine ⟨?_,‖fderiv ℝ f 0‖+1,by positivity,R,hR,fun x hx => ⟨(h hx).1.differentiableAt,(h hx).2⟩⟩
  rw [hi]
  exact (I.analyticAt_bilinear _).comp (hf.prod hf)

end UniqueCFT.Rigidity.Velocity.Grove
end
