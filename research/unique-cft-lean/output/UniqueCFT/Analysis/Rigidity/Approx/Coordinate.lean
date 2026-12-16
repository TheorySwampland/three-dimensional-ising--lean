module

public import UniqueCFT.Analysis.Rigidity.Approx.LiftRoot
public import UniqueCFT.Analysis.Rigidity.Approx.CoordinateLine

/-! The single-coordinate Hensel step over a fixed parameter ring.
All remaining variables stay unchanged, and the change in the selected
variable is divisible by both the diagonal derivative and the
normalized residual as a product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Hensel
open scoped Classical

variable {δ τ : Type} [Finite δ] [Finite τ] [DecidableEq δ]
    {f : MvPowerSeries δ ℂ} {w : δ → MvPowerSeries τ ℂ} {c d : MvPowerSeries τ ℂ}

theorem Conv.hensel_at (hf : Conv f) (j : δ) (hw : ∀ i, Conv (w i))
    (hw₀ : ∀ i, constantCoeff (w i) = 0)
    (hd : MvPowerSeries.subst w (MvPowerSeries.pderiv j f) = d)
    (hd' : d ≠ 0) (hc : constantCoeff c = 0)
    (he : MvPowerSeries.subst w f = d^2*c) :
    ∃ t : MvPowerSeries τ ℂ, Conv t ∧ constantCoeff t = 0 ∧ c ∣ t ∧
      Conv (w j+d*t) ∧ constantCoeff (w j+d*t) = 0 ∧
        MvPowerSeries.subst (Function.update w j (w j+d*t)) f = 0 := by
  have hdv : Conv d := hd ▸ (hf.pderiv j).subst hw hw₀
  have hcv : Conv c := (hf.subst hw hw₀).div (hdv.pow 2) (pow_ne_zero 2 hd') he
  apply along (F := fun y => MvPowerSeries.subst (Function.update w j y) f)
    (hw j) (hw₀ j) hdv hcv hc
  obtain ⟨g,hg,hq⟩ := update_expansion hf j hw hw₀
  exact ⟨g,hg,fun y hy => (hq y hy).trans (by rw [hd,he])⟩

end UniqueCFT.Rigidity.Approx
end
