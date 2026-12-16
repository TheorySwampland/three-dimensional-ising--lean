module

public import UniqueCFT.Selection.ChartWeak
public import UniqueCFT.Analysis.Rigidity.Chain.WeakRelative

/-! The analytic drift on the finite-dimensional center admits
arbitrarily accurate primitives of the given relative pairing. This
provides the chart control on every non-isolated family of fixed points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : E → E} {q : E} (M : Germ T q)
    {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ}

theorem weak_control (hb : Relative G M.drift) (ht : AnalyticAt ℝ T q) : M.Control := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  exact M.weak_control_of_local hb ht (hb.local_weak (M.analytic_drift ht))

end UniqueCFT.Rigidity.Germ
end
