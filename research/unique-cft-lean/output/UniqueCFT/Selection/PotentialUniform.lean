module

public import UniqueCFT.Selection.PotentialCoverage
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The power cutoff is the mixture of uniform initial angular
intervals with mixing density equal to the work density. This form
of the identity is valid for singular integrable power cutoffs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Real Set Filter

def edgeDensity (p u : ℝ) := workDensity p u / u

variable {p w : ℝ}

theorem edgeDensity.derivative (p : ℝ) (hw : 0 < w) :
    HasDerivAt (fun u => -powerDensity p u) (edgeDensity p w) w := by
  have hd : DifferentiableAt ℝ (powerDensity p) w := by
    have h := Real.hasDerivAt_rpow_const (x := w) (p := p-1) (Or.inl hw.ne')
    exact (h.differentiableAt.mul (angleCut.smooth.differentiable (by simp) w)).const_mul _
  rw [edgeDensity,workDensity.deriv_eq p hw,neg_mul,mul_comm w,neg_div,
    mul_div_cancel_right₀ _ hw.ne']
  exact hd.hasDerivAt.neg

theorem edgeDensity.measurable (p : ℝ) : Measurable (edgeDensity p) :=
  (workDensity.measurable p).div measurable_id

theorem edgeDensity.nonneg (hp : 0 < p) (hp' : p < 1) (hw : 0 < w) :
    0 ≤ edgeDensity p w := div_nonneg (workDensity.dominates hp hp' hw.le).1 hw.le

theorem edgeDensity.integrable (hp : 0 < p) (hw : w ∈ Ioc 0 1) :
    IntegrableOn (edgeDensity p) (Ioc w 1) := by
  apply (((workDensity.finite hp).mono_set (Ioc_subset_Ioc_left hw.1.le)).abs.div_const w).mono'
    (edgeDensity.measurable p).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs,edgeDensity,abs_div,abs_of_pos (hw.1.trans hu.1)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hw.1 hu.1.le

theorem edgeDensity.mass (hp : 0 < p) (hw : w ∈ Ioc 0 1) :
    (∫ u in Ioc w 1, edgeDensity p u) = powerDensity p w := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.2).mpr
    (edgeDensity.integrable hp hw)
  have hc : ContinuousOn (fun u => -powerDensity p u) (Icc w 1) :=
    fun _ hu => (edgeDensity.derivative p (hw.1.trans_le hu.1)).continuousAt.continuousWithinAt
  rw [←intervalIntegral.integral_of_le hw.2,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hw.2 hc (fun _ hu => edgeDensity.derivative p (hw.1.trans hu.1)) hi]
  rw [powerDensity,angleCut.upper (by norm_num : (3/4:ℝ) ≤ 1)]
  simp

def angularTriangle (p u w : ℝ) := if w < u then edgeDensity p u else 0

theorem angularTriangle_measurable (p : ℝ) :
    Measurable (Function.uncurry (angularTriangle p)) :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    ((edgeDensity.measurable p).comp measurable_fst) measurable_const

theorem angularTriangle_row (hp : 0 < p) (hw : w ∈ Ioc 0 1) :
    IntegrableOn (fun u => angularTriangle p u w) (Ioc 0 1) ∧
    (∫ u in Ioc 0 1, angularTriangle p u w) = powerDensity p w := by
  have he : (fun u => angularTriangle p u w) = (Ioi w).indicator (edgeDensity p) := by
    ext u
    simp only [angularTriangle,indicator,mem_Ioi]
  have hs : Ioc 0 1 ∩ Ioi w = Ioc w 1 := by
    ext u
    exact ⟨fun hu => ⟨hu.2,hu.1.2⟩,fun hu => ⟨⟨hw.1.trans hu.1,hu.2⟩,hu.1⟩⟩
  rw [he,integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    inter_comm (Ioi w),setIntegral_indicator measurableSet_Ioi,hs]
  exact ⟨edgeDensity.integrable hp hw,edgeDensity.mass hp hw⟩

end UniqueCFT.Selection
end
