module

public import UniqueCFT.Analysis.Rigidity.Approx.RealizeAnalytic
public import UniqueCFT.Analysis.Rigidity.Approx.RealizeRing
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Every realized germ has an analytic representative, with its value
at the origin given by the constant term of the formal series. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Filter
open scoped Topology ContDiff

variable {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ}

theorem Conv.smooth (h : Conv f) (n : ℕ) : ContDiffAt ℝ n (eval f) 0 :=
  h.analytic.contDiffAt

theorem realize_rep (f : convergent σ) :
    ∃ u : (σ → ℝ) → ℂ, realize σ f = ↑u ∧ AnalyticAt ℝ u 0 ∧
      u 0 = constantCoeff f.val :=
  ⟨eval f.val,realize_eq f,Conv.analytic f.property,eval_zero f.val⟩

end UniqueCFT.Rigidity.Approx
end
