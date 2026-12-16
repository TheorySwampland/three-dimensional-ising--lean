module

public import UniqueCFT.Analysis.Rigidity.Approx.Correction
public import UniqueCFT.Analysis.Rigidity.Approx.Expansion
public import UniqueCFT.Analysis.Rigidity.Approx.Derivative
public import UniqueCFT.Analysis.Rigidity.Approx.Cancel
import Mathlib.Tactic.Ring

/-! An equation with a possibly nonunit diagonal derivative is
soluble whenever the residual is its square times a centered series.
The normalized correction is a multiple of that series. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Hensel
open scoped Classical

variable {σ : Type} [Finite σ] {c d w : MvPowerSeries σ ℂ}
    {f : MvPowerSeries (Option σ) ℂ}

theorem Hensel.along {F : MvPowerSeries σ ℂ → MvPowerSeries σ ℂ}
    (hw : Conv w) (hw₀ : constantCoeff w = 0) (hd : Conv d)
    (hc : Conv c) (hc₀ : constantCoeff c = 0)
    (he : ∃ g : MvPowerSeries (Option σ) ℂ, Conv g ∧
      ∀ y : MvPowerSeries σ ℂ, constantCoeff y = 0 →
      F y = (subst (assign y) g * (y-w) + d) * (y-w) + d^2*c) :
    ∃ t : MvPowerSeries σ ℂ, Conv t ∧ constantCoeff t = 0 ∧ c ∣ t ∧
      Conv (w+d*t) ∧ constantCoeff (w+d*t) = 0 ∧ F (w+d*t) = 0 := by
  obtain ⟨g,hg,hF⟩ := he
  obtain ⟨t,ht,ht₀,htc,heq⟩ := correction hc hc₀ hw hw₀ hd hg
  have hz : constantCoeff (w+d*t) = 0 := by rw [map_add,map_mul,hw₀,ht₀,mul_zero,add_zero]
  refine ⟨t,ht,ht₀,htc,hw.add (hd.mul ht),hz,?_⟩
  rw [hF _ hz,add_sub_cancel_left]
  calc
    _ = d^2 * (c + t * (1 + t * subst (assign (w+d*t)) g)) := by ring
    _ = 0 := by rw [heq,mul_zero]

theorem Conv.hensel (hf : Conv f) (hw : Conv w) (hw₀ : constantCoeff w = 0)
    (hd : MvPowerSeries.subst (assign w) (MvPowerSeries.pderiv none f) = d)
    (hd' : d ≠ 0) (hc : constantCoeff c = 0)
    (he : MvPowerSeries.subst (assign w) f = d^2*c) :
    ∃ t : MvPowerSeries σ ℂ, Conv t ∧ constantCoeff t = 0 ∧ c ∣ t ∧
      Conv (w+d*t) ∧ constantCoeff (w+d*t) = 0 ∧
        MvPowerSeries.subst (assign (w+d*t)) f = 0 := by
  have hdv : Conv d := hd ▸ conv_apply (hf.pderiv none) hw hw₀
  have hcv : Conv c := (conv_apply hf hw hw₀).div (hdv.pow 2) (pow_ne_zero 2 hd') he
  apply along (F := fun y => MvPowerSeries.subst (assign y) f) hw hw₀ hdv hcv hc
  obtain ⟨g,hg,hq⟩ := expansion hf hw hw₀ hd
  exact ⟨g,hg,fun y hy => (hq y hy).trans (by rw [he])⟩

end UniqueCFT.Rigidity.Approx
end
