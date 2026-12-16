module

public import UniqueCFT.Lattice.Inner.Polygon.Tip
import Mathlib.Tactic.Ring

/-! The polygon input can be stated with the unsmoothed normalized
moment of the physical angular residual. Its time convolution is
exactly the moment of the smoothed derivatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

/-- Unsmoothed normalized slope moment. -/
def rawPolygonMoment (ν : CriticalState) (γ t : ℝ) :=
  slopeMoment γ (fun v => residual ν (fun _ => 1) v t)

variable (ν : CriticalState) {α γ : ℝ}

private theorem raw_joint (hα : 0 < α) (hγ : 0 < γ) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ => timeKernel α p.1 *
      (γ * p.2 ^ (γ-1) * residual ν (fun _ => 1) p.2 (t+p.1)))
      (volume.prod (volume.restrict (Ioc 0 1))) := by
  have h₁ := (horizontal_angle unitTest).slope_weighted ν hα t
  have h₂ := (integrable_power (show -1 < γ-1 by linarith only [hγ]) zero_le_one).const_mul γ
  have hm : Measurable (fun p : ℝ × ℝ => timeKernel α p.1 *
      (γ * p.2 ^ (γ-1) * residual ν (fun _ => 1) p.2 (t+p.1))) :=
    ((measurable_kernel α).comp measurable_fst).mul
      (((measurable_snd.pow_const _).const_mul _).mul
        (measurable_profileRemainder (planeStripEntropy ν)
          (continuous_exp.measurable.comp (measurable_const.add measurable_fst))
          measurable_snd measurable_const))
  refine (h₁.mul_prod h₂).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioc)] with p hp
  have ht := residual_bounds ν unitTest hp.1.le (t+p.1)
  have hh := mul_nonneg hγ.le (rpow_nonneg hp.1.le (γ-1))
  have hk := timeKernel_nonneg hα p.1
  rw [Real.norm_of_nonneg (mul_nonneg hk (mul_nonneg hh ht.1))]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 hh) hk).trans_eq (by ring)

theorem rawPolygonMoment_weighted (hα : 0 < α) (hγ : 0 < γ) (t : ℝ) :
    Weighted α (rawPolygonMoment ν γ) t := by
  have hi := (raw_joint ν hα hγ t).integral_prod_left
  simp only [integral_const_mul] at hi
  exact hi

theorem rawPolygonMoment_smooth (hα : 0 < α) (hγ : 0 < γ) (t : ℝ) :
    smooth α (rawPolygonMoment ν γ) t = polygonMoment ν α γ t := by
  unfold smooth rawPolygonMoment slopeMoment
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (raw_joint ν hα hγ t)]
  unfold polygonMoment slopeMoment straightDerivative residualMean smooth
  exact integral_congr_ae (.of_forall fun v => by
    simp only [mul_left_comm (timeKernel α _) (γ * _), integral_const_mul])

end UniqueCFT.Selection.FiniteArm
end
