module

public import UniqueCFT.Analysis.Rigidity.Arc.Series
public import UniqueCFT.Analysis.Rigidity.Approx.RealizeInjective
public import UniqueCFT.Analysis.Rigidity.Approx.TaylorEval

/-! The formal Jacobian and the Taylor expansion of the analytic
Jacobian agree in the basis used by the finite jet tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Module Filter MvPowerSeries Approx
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scalar_derivative {f g : (ι → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (j : ι)
    (he : g =ᶠ[𝓝 0] fun x => fderiv ℝ f x (Pi.single j 1)) :
    scalar g = pderiv j (scalar f) := by
  have hh : Approx.eval (scalar f) =ᶠ[𝓝 0] Complex.ofRealCLM ∘ f := eval_taylor hf
  apply Conv.eval_injective (conv_taylor hg) ((conv_taylor hf).pderiv j)
  filter_upwards [he,eval_taylor hg,(conv_taylor hf).eval_pderiv j,hh.fderiv (𝕜 := ℝ),
    hf.eventually_analyticAt] with x h₁ h₂ h₃ h₄ h₅
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x h₅.differentiableAt.hasFDerivAt
  exact h₂.trans ((congrArg Complex.ofReal h₁).trans (by
    change _ = Approx.eval (pderiv j (scalar f)) x
    rw [show Approx.eval (pderiv j (scalar f)) x =
      fderiv ℝ (Approx.eval (scalar f)) x (Pi.single j 1) from h₃,h₄,hd.fderiv]
    rfl))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) {F : E → E}

theorem scalar_column (h : AnalyticAt ℝ F 0) (i j : ι) :
    scalar (column b F i j) = pderiv j (scalar (residual b F i)) :=
  scalar_derivative (analytic_residual b h i) (analytic_column b h i j) j
    (column_eq b h i j)

end UniqueCFT.Rigidity.Arc
end
