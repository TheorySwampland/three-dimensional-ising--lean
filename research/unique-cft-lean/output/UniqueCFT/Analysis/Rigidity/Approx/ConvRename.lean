module

public import UniqueCFT.Analysis.Rigidity.Approx.Subst
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-! Convergence after relabelling a finite set of variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ τ : Type} [Finite σ] {f : MvPowerSeries σ ℂ}

theorem Conv.rename (e : σ → τ) (h : Conv f) : Conv (MvPowerSeries.rename e f) := by
  rw [rename_eq_subst]
  exact h.subst (fun i => Conv.X (e i)) (fun i => constantCoeff_X (e i))

end UniqueCFT.Rigidity.Approx
end
