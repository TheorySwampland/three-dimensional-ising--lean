module

public import UniqueCFT.Analysis.Rigidity.Curve.Select
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Simultaneous decrease of finitely many analytic functions.
Every observable has its own relative speed in a common compact
positive interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Filter Set
open scoped Topology

def Simultaneous (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ S : Finset (E → ℝ), (∀ f ∈ S, AnalyticAt ℝ f 0 ∧ f 0 = 0) →
    ∃ C ≥ (1:ℝ), ∀ᶠ x in 𝓝 (0:E), ∃ V : E, ∀ f ∈ S,
      ∃ k ∈ Icc (1:ℝ) C, fderiv ℝ f x V = -k*f x

end UniqueCFT.Rigidity.Velocity
end
