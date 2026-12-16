module

public import UniqueCFT.Lattice.Inner.Saturation.Contact
public import UniqueCFT.Lattice.Inner.Symmetry
public import UniqueCFT.Entropy.Inner.Profile
public import UniqueCFT.Entropy.Inner.Saturation.Family
public import UniqueCFT.Lattice.Loop.Time
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The retained angular slope on the critical plane. Its kernel average
dominates the expected contact slope of the limiting net. Only the
masked budget, not the total unmasked angular integral, enters the bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter Set Real Selection Entropy Entropy.Sweep Entropy.Sweep.Inner
open Entropy.Sweep.Inner.Saturation
open QFTModel.Ising3D (CriticalState)
open scoped Topology ENNReal

namespace Entropy.Sweep.Inner.Saturation

/-- Relative contacts in logarithmic coordinates. -/
def maskedArms (ν : CriticalState) (w : ℝ → ℝ) (t : ℝ) :=
  relativeContact (planeEntropy ν) (exp t) (angleMask w (exp t))

/-- The retained first slope, expressed only in terms of finite arms. -/
def maskedSlope (ν : CriticalState) (w : ℝ → ℝ) (t : ℝ) := armSlope (maskedArms ν w t)

variable (ν : CriticalState) {w : ℝ → ℝ} {e α : ℝ}

theorem maskedSlope_eq (h : Mask (angleMask w) e) (t : ℝ) :
    maskedSlope ν w t = ∫ θ in Ioo 0 (π/2), w θ * fullProfile (planeEntropy ν) (exp t) θ :=
  armSlope_profile (planeStripEntropy ν) (planeEntropy_horizontalFlip ν) (exp_pos t) h

theorem maskedArms_law (h : Mask (angleMask w) e) (t : ℝ) :
    ArmLaw (maskedArms ν w t) (straightLog (planeEntropy ν) t) :=
  relative_armLaw (planeStripEntropy ν) (exp_pos t) h (angleMask_add w _)

theorem maskedArms_family (h : Mask (angleMask w) e) (t : ℝ) :
    ArmFamily (fun s => maskedArms ν w (t+s)) where
  law s := (maskedArms_law ν h (t+s)).sharp
  measured a b _ _ := (measurable_weightedContact (planeEntropy ν) b a h).comp
    (continuous_exp.measurable.comp (measurable_const.add measurable_id))

theorem maskedSlope_integrable (h : Mask (angleMask w) e) (hα : 0 < α) (t : ℝ) :
    Integrable (fun s => maskedSlope ν w (t+s)) (timeMeasure α) := by
  have ht := (timeMeasure.integrable_iff hα (fun s => straightLog (planeEntropy ν) (t+s))).mpr
    ((planeStraightSmooth ν hα).1 t)
  exact ht.mono_nonneg (maskedArms_family ν h t).measurable_slope.aestronglyMeasurable
    (.of_forall fun s => (maskedArms_law ν h (t+s)).slope_nonneg)
    (.of_forall fun s => (maskedArms_law ν h (t+s)).slope_bound)

theorem maskedSlope_lintegral (h : Mask (angleMask w) e) (hα : 0 < α) (t : ℝ) :
    (∫⁻ s, ENNReal.ofReal (maskedSlope ν w (t+s)) ∂timeMeasure α) =
      ENNReal.ofReal (Loop.smooth α (maskedSlope ν w) t) := by
  rw [← timeMeasure.smooth hα]
  exact (ofReal_integral_eq_lintegral_ofReal (maskedSlope_integrable ν h hα t)
    (.of_forall fun s => (maskedArms_law ν h (t+s)).slope_nonneg)).symm

end Entropy.Sweep.Inner.Saturation

namespace ContactTransfer.WindowTrials

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {t ε : ℕ → ℝ}
    {α : ℝ} {w : ℕ → ℝ → ℝ}
    (h : WindowTrials Ω M (fun j => exp (t j))) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : ∀ r : ℝ, 0 < r → CircleCover M r)
    (ht : Tendsto t atTop atTop)
    (hw : ∀ j, Mask (angleMask (w j)) (ε j)) (hε : ∀ j, 0 ≤ ε j)
    (he : Tendsto ε atTop (𝓝 0)) (hα : 0 < α)

include h hΩ hm hc ht hw hε he hα

theorem masked_lower :
    LowerContact (timeMeasure α) (fun s => relativeCut Ω M (exp s))
      (fun j s => maskedArms ν (w j) (t j+s)) where
  target a b ha hb := by
    have hm' := (measurable_cutContact hΩ hm hc ha hb).comp continuous_exp.measurable
    refine hm'.aemeasurable.congr (.of_forall fun s => ?_)
    exact indicator_of_mem (exp_pos s) _
  measured j a b ha hb := ((maskedArms_family ν (hw j) (t j)).measured a b ha hb).aemeasurable
  nonneg j a b ha hb := .of_forall fun s =>
    (maskedArms_law ν (hw j) (t j+s)).nonneg _ _ ha.le hb.le
  lower a b C ha hb hC := by
    have hN : Tendsto (fun j => exp (t j)) atTop atTop := tendsto_exp_atTop.comp ht
    have hh := h.masked_time ν hΩ hm hc hN (fun _ => exp_pos _) (m := fun j => angleMask (w j))
      hw hε he ha hb hC hα
    simpa only [maskedContact,maskedArms,relativeContact,relativeCut,exp_add] using hh

/-- The weighted Fatou bound before imposing any finite budget. -/
theorem masked_fatou :
    (∫⁻ s, ENNReal.ofReal (timeKernel α s) * contactSlope (relativeCut Ω M (exp s))) ≤
      liminf (fun j => ENNReal.ofReal (Loop.smooth α (maskedSlope ν (w j)) (t j))) atTop := by
  let := timeMeasure.probability hα
  have ht' := (h.masked_lower ν hΩ hm hc ht hw hε he hα).fatou
    (S := fun j s => maskedSlope ν (w j) (t j+s))
    (fun j => (maskedArms_family ν (hw j) (t j)).measurable_slope.aemeasurable)
    (.of_forall fun s j a b ha hb =>
      (maskedArms_family ν (hw j) (t j)).law s |>.bound a b ha.le hb.le)
  rw [timeMeasure.lintegral] at ht'
  simpa only [maskedSlope_lintegral ν (hw _) hα] using ht'

end ContactTransfer.WindowTrials
end UniqueCFT
end
