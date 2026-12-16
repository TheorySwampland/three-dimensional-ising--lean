module

public import UniqueCFT.Lattice.Report.Brook
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Finite Brook reconstruction is uniformly Lipschitz on any box of
conditional probabilities bounded away from zero. Neither consistency
nor an infinite-volume conditional law is needed in this estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Brook

open Set
open scoped Classical NNReal

variable {I A W : Type} [DecidableEq I] [Fintype I] [Fintype A] [Fintype W]

def observations (a : I → A) (f : W → (I → A) → ℝ) (q : Entry I A → ℝ) (w : W) : ℝ :=
  ∑ x, mass q a x * f w x

theorem observations_lipschitz (a : I → A) (f : W → (I → A) → ℝ)
    {c : ℝ} (hc : 0 < c) :
    ∃ K, LipschitzOnWith K (observations a f)
      (Icc (fun _ => c) (fun _ => 1)) := by
  let S : Set (Entry I A → ℝ) := Icc (fun _ => c) (fun _ => 1)
  have h : ContDiffOn ℝ 1 (observations a f) S := by
    intro q hq
    have hp : Positive q := fun z => hc.trans_le (hq.1 z)
    have ha : AnalyticAt ℝ (observations a f) q := by
      apply analyticAt_pi_iff.mpr
      intro w
      exact Finset.analyticAt_fun_sum _ fun x _ =>
        (hp.mass_analytic a x).mul (analyticAt_const (v := f w x))
    exact ha.contDiffAt.contDiffWithinAt
  exact h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc

end UniqueCFT.Report.Brook
end
