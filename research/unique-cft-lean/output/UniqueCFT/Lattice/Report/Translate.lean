module

public import UniqueCFT.Lattice.Report.Forget
public import UniqueCFT.Lattice.Mirror.Translate

/-! Moving the single-cell estimate to a translated copy of a block.
The exterior likelihoods and interior test can be arbitrary in the
translated coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open scoped Classical

variable {ν : CriticalState} {s D B S T : Finset Site} {K f L : SpinConfiguration → ℝ}
  {ε δ : ℝ}

theorem Forgets.mono (h : Forgets ν S D K ε) (hs : s ⊆ S) (hd : D ⊆ T) (he : ε ≤ δ) :
    Forgets ν s T K δ :=
  fun B hB L M f hl hm hf hn hn' hb hp hp' =>
    (h B (Disjoint.mono_right hd hB) L M f hl hm (hf.mono hs) hn hn' hb hp hp').trans he

theorem Forgets.congr (h : Forgets ν s D K ε) (he : ∀ σ, K σ = L σ) :
    Forgets ν s D L ε := funext he ▸ h

theorem shiftReading_cancel (d : Site) (K : SpinConfiguration → ℝ) :
    shiftReading (-d) (shiftReading d K) = K := by
  ext σ
  simp [shiftReading]

theorem shift_weightedMean (ν : CriticalState) (d : Site) (hf : SpinLocal s f)
    (hL : SpinLocal B L) :
    weightedMean ν (shiftReading d L) (shiftReading d f) = weightedMean ν L f := by
  unfold weightedMean
  rw [← hL.integral_translate ν d]
  exact congrArg (· / _) ((hL.product hf).integral_translate ν d)

theorem Forgets.translate (h : Forgets ν s D K ε) (hK : SpinLocal s K) (d : Site) :
    Forgets ν (Grid.translate d s) (Grid.translate d D) (shiftReading d K) ε := by
  intro B hB L M f hl hm hf hn hn' hb hp hp'
  have hd : Disjoint (Grid.translate (-d) B) D := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    have hx := mem_translate.mp hi
    rw [sub_neg_eq_add] at hx
    exact Finset.disjoint_left.mp hB hx (mem_translate.mpr (by simpa using hi'))
  have hf' : SpinLocal s (shiftReading (-d) f) := by
    refine (hf.shift (-d)).mono ?_
    intro i hi
    simpa only [mem_translate, sub_neg_eq_add, add_sub_cancel_right] using hi
  have hm₁ (W : SpinConfiguration → ℝ) (hw : SpinLocal B W) :
      (∫ σ, shiftReading (-d) W σ * K σ ∂ν.val.toMeasure) =
        ∫ σ, W σ * shiftReading d K σ ∂ν.val.toMeasure := by
    conv_lhs => arg 2; ext σ; rw [← shiftReading_cancel d K]
    exact (hw.product (hK.shift d)).integral_translate ν (-d)
  have hm₂ (W : SpinConfiguration → ℝ) (hw : SpinLocal B W) :
      weightedMean ν (fun σ => shiftReading (-d) W σ * K σ) (shiftReading (-d) f) =
        weightedMean ν (fun σ => W σ * shiftReading d K σ) f := by
    conv_lhs => arg 2; ext σ; rw [← shiftReading_cancel d K]
    exact shift_weightedMean ν (-d) hf (hw.product (hK.shift d))
  rw [← hm₂ L hl, ← hm₂ M hm]
  apply h _ hd _ _ _ (hl.shift (-d)) (hm.shift (-d)) hf'
    (fun _ => hn _) (fun _ => hn' _) (fun _ => hb _)
  · rwa [hm₁ L hl]
  · rwa [hm₁ M hm]

end UniqueCFT.Report
end
