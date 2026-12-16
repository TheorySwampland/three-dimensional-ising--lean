module

public import UniqueCFT.Analysis.Rigidity.Slice
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Intertwining of the derivative of the physical map with the
Jacobian of the finite-dimensional equation on its lifted slice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : E → E} {q : E} (M : Germ T q)

theorem lift_limit : Tendsto M.lift (𝓝 0) (𝓝 q) := by
  simpa only [M.lift_zero] using M.lift_derivative.continuousAt.tendsto

theorem jacobian_of_derivatives
    (ht : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ T x)
    (hl : ∀ᶠ x in 𝓝 (0 : M.Base), DifferentiableAt ℝ M.lift x)
    (hd : ∀ᶠ x in 𝓝 (0 : M.Base), DifferentiableAt ℝ M.drift x) :
    ∀ᶠ x in 𝓝 (0 : M.Base), ∀ u : M.Base,
      fderiv ℝ T (M.lift x) (fderiv ℝ M.lift x u) - fderiv ℝ M.lift x u =
        (fderiv ℝ M.drift x u : E) := by
  filter_upwards [M.lift_limit.eventually ht,hl,hd,eventually_eventually_nhds.mpr M.lift_identity]
    with x h₁ h₂ h₃ he u
  have h₄ := (h₁.hasFDerivAt.comp x h₂.hasFDerivAt).sub h₂.hasFDerivAt
  have h₅ := M.Base.subtypeL.hasFDerivAt.comp x h₃.hasFDerivAt
  have heq : (fun y => T (M.lift y) - M.lift y) =ᶠ[𝓝 x] M.Base.subtypeL ∘ M.drift :=
    he.mono fun _ h => h.2
  have h := h₄.unique (h₅.congr_of_eventuallyEq heq)
  exact congrArg (fun L : M.Base →L[ℝ] E => L u) h

theorem jacobian (hT : AnalyticAt ℝ T q) :
    ∀ᶠ x in 𝓝 (0 : M.Base), ∀ u : M.Base,
      fderiv ℝ T (M.lift x) (fderiv ℝ M.lift x u) - fderiv ℝ M.lift x u =
        (fderiv ℝ M.drift x u : E) := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  have : CompleteSpace M.Base := FiniteDimensional.completeSpace ℝ _
  exact M.jacobian_of_derivatives
    (hT.eventually_analyticAt.mono fun _ h => h.differentiableAt)
    ((M.analytic_lift hT).eventually_analyticAt.mono fun _ h => h.differentiableAt)
    ((M.analytic_drift hT).eventually_analyticAt.mono fun _ h => h.differentiableAt)

end UniqueCFT.Rigidity.Germ
end
