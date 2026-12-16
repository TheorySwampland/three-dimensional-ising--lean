module

public import UniqueCFT.Lattice.Loop.ForceSolo
public import UniqueCFT.Selection.PotentialSectorBand
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual single-shoulder error for any angle of the endpoint
test is bounded by the same cap and finite-arm remainder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep.Shoulder FiniteArm

variable {ν : CriticalState} {α η c D K A β p ε : ℝ}

theorem tipMean_band (ν : CriticalState) (hα : 0 < α) (hp : 0 < p)
    (hp' : p ≤ 1/12) (hc : 0 < c) (hc' : c ≤ 1)
    (hε : ε ∈ Ioc 0 1) (hb : β ∈ Icc (ε/2) ε) (t : ℝ) :
    tipMean ν α c β t ≤ (2 / c^2 + 1) * capMean ν α p ε t := by
  have hi := (capMean_integrable ν hα hp hε.1 t).const_mul (2 / c^2 + 1)
  have hm : Measurable (fun z => capCharge c (1/12) β 1 z.2 * capSignal ν α t z) :=
    (capCharge.measurable measurable_const measurable_snd _ _ _).mul (capSignal_measurable ν α t)
  have hu : ∀ᵐ z ∂capLaw, capCharge c (1/12) β 1 z.2 * capSignal ν α t z ≤
      (2 / c^2 + 1) * (capWeight p ε z.2 * capSignal ν α t z) := by
    filter_upwards [capSignal_nonneg ν hα t] with z hz
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (capCharge.band hp hp' hc hc' hε hb hz.1) hz.2
  have hn : ∀ᵐ z ∂capLaw, 0 ≤ capCharge c (1/12) β 1 z.2 * capSignal ν α t z := by
    filter_upwards [capSignal_nonneg ν hα t] with z hz
    exact mul_nonneg (capCharge.nonneg _ _ ((half_pos hε.1).trans_le hb.1) hz.1 zero_le_one) hz.2
  rw [capMean, ←integral_const_mul]
  exact integral_mono_ae (hi.mono_nonneg hm.aestronglyMeasurable hn hu) hi hu

theorem FarArmBound.solo_band (h : FarArmBound ν α η c D K A)
    (hα : 0 < α) (hη : η ≤ 1) (hp : 0 < p) (hp' : p ≤ 1/12)
    (hc : 0 < c) (hc' : c ≤ 1) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hε : ε ∈ Ioc 0 η) (hb : β ∈ Icc (ε/4) (ε/3)) (t : ℝ) :
    Weighted α (fun s => soloError (planeEntropy ν) (exp s) β) t ∧
    smooth α (fun s => soloError (planeEntropy ν) (exp s) β) t ≤
      64*A*ε^(1/32:ℝ)*(1+armReading ν α 1 t) +
      (K+1) * ((2/c^2+1) * capMean ν α p ε t) := by
  have h₂ : 2 * β ∈ Icc (ε/2) ε :=
    ⟨by linarith only [hb.1],by linarith only [hb.2,hε.1]⟩
  have hx := (half_pos hε.1).trans_le h₂.1
  have he : η < π := hη.trans_lt (by linarith only [pi_gt_three])
  obtain ⟨hi,hu⟩ := h.solo hα he hc hD hK hA ⟨hx,h₂.2.trans hε.2⟩ t
  have hj : 0 ≤ 1 + armReading ν α 1 t :=
    add_nonneg zero_le_one (smooth_nonneg hα (fun s => (latticeSecant.bounds ν zero_lt_one s).1) t)
  refine ⟨hi,hu.trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hx.le h₂.2 (by norm_num)) (by positivity)) hj
  exact mul_le_mul_of_nonneg_left (tipMean_band ν hα hp hp' hc hc'
    ⟨hε.1,hε.2.trans hη⟩ h₂ t) (by positivity)

end UniqueCFT.Selection.Loop
end
