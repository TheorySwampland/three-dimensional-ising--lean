module

public import UniqueCFT.Analysis.Rigidity.Reciprocal
public import UniqueCFT.Analysis.Rigidity.Quadratic
public import UniqueCFT.Analysis.Rigidity.RadialCase
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The analytic square on the lifted slice uses only the constant
part of the physical pairing. This keeps the scalar function analytic
even if the full varying pairing is merely continuously differentiable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : E → E} {q : E} (M : Germ T q)
    {B : M.Base → E →L[ℝ] E →L[ℝ] ℝ}

def driftSquare (B : M.Base → E →L[ℝ] E →L[ℝ] ℝ) : M.Base → ℝ :=
  square (M.pairing B) M.drift

theorem driftSquare_eq (x : M.Base) :
    M.driftSquare B x = B 0 (M.drift x) (M.drift x) := by
  rw [driftSquare,square,M.pairing_apply,M.lift_derivative.hasFDerivAt.fderiv]
  rfl

theorem driftSquare_zero : M.driftSquare B 0 = 0 := by
  rw [M.driftSquare_eq,M.drift_zero]
  simp

theorem analytic_driftSquare (hT : AnalyticAt ℝ T q) :
    AnalyticAt ℝ (M.driftSquare B) 0 := square_analytic (M.analytic_drift hT)

theorem hasCenter_of_square (hT : AnalyticAt ℝ T q) (hB : M.Reciprocal B)
    (hcone : ∀ r > (0:ℝ), ∃ s ∈ Ioc (0:ℝ) r,
      Nonempty (ControlledCone (closedBall (0:M.Base) s) (fun x => √(M.driftSquare B x))))
    {c θ : ℝ} (hc : 0 < c) (hθ : 1/2 ≤ θ) (hθ' : θ < 1)
    (hg : ∀ᶠ x in 𝓝 (0:M.Base), 0 < M.driftSquare B x →
      c*(M.driftSquare B x)^θ ≤ ‖fderiv ℝ (M.driftSquare B) x‖) :
    Nonempty (Center M.drift) := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  refine (M.relative hT hB).hasCenter_of_square hcone hc hθ hθ' ?_
  filter_upwards [hg,(M.analytic_driftSquare (B := B) hT).eventually_analyticAt] with x hx hA
  exact fun hpos => ⟨_,hA.differentiableAt.hasFDerivAt,hx hpos⟩

theorem hasCenter_of_order (hT : AnalyticAt ℝ T q) (hB : M.Reciprocal B)
    (d : TransverseOrder M.drift) : Nonempty (Center M.drift) := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  exact (M.relative hT hB).hasCenter_of_order d

end UniqueCFT.Rigidity.Germ
end
