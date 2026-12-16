module

public import UniqueCFT.Lattice.Inner.Polygon.Remainder

/-! Interchanging physical time and front length in the residual
reading. The original unsmoothed straight slope controls the product
integral, including the discarded part of the transport mask. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

variable (ν : CriticalState) {α v σ p C η ε : ℝ} {w : ℝ → ℝ}

private theorem integrable_joint (hα : 0 < α) (hw : AngleTest w) (t v : ℝ) :
    Integrable (fun p : ℝ × ℝ => timeKernel α p.1 * residual ν w p.2 (t+p.1))
      (volume.prod (volume.restrict (Ioc 0 v))) := by
  have hm : Measurable (fun p : ℝ × ℝ => timeKernel α p.1 * residual ν w p.2 (t+p.1)) :=
    ((measurable_kernel α).comp measurable_fst).mul
      (measurable_profileRemainder (planeStripEntropy ν)
        (continuous_exp.measurable.comp (measurable_const.add measurable_fst))
        measurable_snd hw.measurable)
  refine (((horizontal_angle hw).slope_weighted ν hα t).comp_fst
    (volume.restrict (Ioc 0 v))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
  have h := residual_bounds ν hw (le_of_lt hp.1) (t+p.1)
  rw [Real.norm_of_nonneg (mul_nonneg (timeKernel_nonneg hα _) h.1)]
  exact mul_le_mul_of_nonneg_left h.2 (timeKernel_nonneg hα _)

theorem smooth_cutArm (hα : 0 < α) (hw : AngleTest w) (hv : 0 ≤ v) (t : ℝ) :
    smooth α (cutArm ν (angleMask w) v) t = ∫ u in Ioc 0 v, residualMean ν α w t u := by
  have hi := integrable_joint ν hα hw t v
  unfold residualMean smooth
  rw [← integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [cutArm_profile ν hw.mask hv, residual, integral_const_mul,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]

theorem smooth_excess (hα : 0 < α) (hv : 0 ≤ v) (t : ℝ) :
    smooth α (fun u => excess (planeEntropy ν) (exp u) (v*exp u)) t =
      ∫ s in Ioc 0 v, residualMean ν α (fun _ => 1) t s := by
  have he (u : ℝ) : cutArm ν (angleMask (fun _ => 1)) v u =
      excess (planeEntropy ν) (exp u) (v*exp u) :=
    armLimit_one (planeStripEntropy ν) (exp_pos _) hv
  rw [← smooth_cutArm ν hα unitTest hv, funext he]

theorem armReading_eq (hα : 0 < α) (hv : 0 ≤ v) (t : ℝ) :
    armReading ν α v t = (∫ s in Ioc 0 v, residualMean ν α (fun _ => 1) t s) / v := by
  rw [← smooth_excess ν hα hv]
  simp only [armReading, smooth, latticeSecant, ← mul_div_assoc, integral_div]

theorem loss_eq (hα : 0 < α) (hw : AngleTest w) (t : ℝ) :
    smooth α (unitLoss ν (angleMask w)) t =
      ∫ s in Ioc 0 1, residualMean ν α (fun x => 1-w x) t s := by
  have he : unitLoss ν (angleMask w) = cutArm ν (angleMask (fun x => 1-w x)) 1 :=
    funext ((horizontal_angle hw).unit_complement ν)
  rw [he, smooth_cutArm ν hα hw.complement zero_le_one]

theorem tipMean_eq (hσ : σ ≤ π/2) (α t v : ℝ) :
    residualMean ν α (tipWeight σ) t v =
      smooth α (fun s => ∫ θ in Ioo 0 σ, fullProfile (planeEntropy ν) (exp s) θ -
        capProfile (planeEntropy ν) (exp s) v θ) t := by
  apply congrArg (fun F => smooth α F t)
  exact funext fun _ => profileRemainder_tip hσ _ _ _

end UniqueCFT.Selection.FiniteArm
end
