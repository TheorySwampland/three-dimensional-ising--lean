module

public import UniqueCFT.Selection.Loop.Supported
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Push the smooth label law to ordinary physical radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Real Set Filter
open scoped ENNReal

namespace Loop

variable {a b : ℝ} {φ : ℝ → ℝ}

theorem uniform_shift (h : TimeTest φ) (hab : a < b) (c : ℝ)
    (hc : ∀ x, φ (x-c) ≠ 0 → x ∈ Icc a b) :
    (uniformLabel a b).withDensity (fun x => ENNReal.ofReal ((b-a)*φ (x-c))) = shiftLaw φ c := by
  have hm : Measurable (fun x => ENNReal.ofReal (φ (x-c))) :=
    (h.smooth.continuous.measurable.comp (measurable_id'.sub_const _)).ennreal_ofReal
  have he : (fun x => ENNReal.ofReal ((b-a)*φ (x-c))) =
      ENNReal.ofReal (b-a) • (fun x => ENNReal.ofReal (φ (x-c))) := by
    funext x
    exact ENNReal.ofReal_mul (sub_nonneg.mpr hab.le)
  rw [uniformLabel, he, withDensity_smul_measure, withDensity_smul _ hm, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top,
    one_smul, ← restrict_withDensity measurableSet_Icc]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_withDensity_iff hm).mpr
  filter_upwards with x hx
  exact hc x (ENNReal.ofReal_pos.mp (pos_of_ne_zero hx)).ne'

theorem shift_exp (h : TimeTest φ) (c : ℝ) :
    (shiftLaw φ c).map exp =
    (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (single φ c x)) := by
  let f (x : ℝ) := ENNReal.ofReal (single φ c x)
  have hr : (volume.withDensity f).restrict (Ioi 0) = volume.withDensity f := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_withDensity_iff (single_smooth h c).continuous.measurable.ennreal_ofReal).mpr
    filter_upwards with x hx
    by_contra hn
    simp [single,show ¬ 0 < x from hn] at hx
  ext A hA
  have hs : MeasurableSet (exp ⁻¹' A) := hA.preimage continuous_exp.measurable
  have he : exp '' (exp ⁻¹' A) = A ∩ Ioi 0 := by
    rw [image_preimage_eq_inter_range,range_exp]
  change (shiftLaw φ c).map exp A = volume.withDensity f A
  rw [← hr, Measure.restrict_apply hA, Measure.map_apply continuous_exp.measurable hA,
    shiftLaw, withDensity_apply _ hs, withDensity_apply _ (hA.inter measurableSet_Ioi), ← he,
    lintegral_image_eq_lintegral_abs_deriv_mul (f' := exp) hs
      (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn]
  apply lintegral_congr
  intro x
  dsimp [f]
  rw [single, ite_eq_left (exp_pos _), log_exp, ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_of_pos (exp_pos _), mul_div_cancel₀ _ (exp_pos _).ne']

end Loop

namespace AngularProbe

open Loop

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}

theorem Centered.log_labels (h : Q.Centered) :
    labelLaw P.a P.b Q.χ = (shiftLaw Q.φ (log 3)).prod (shiftLaw Q.φ 0) := by
  have hd := Q.physical.time
  have hw := Q.physical.label.width
  have := uniformLabel.probability hw
  have hm (c : ℝ) : Measurable (fun x => ENNReal.ofReal ((P.b-P.a)*Q.φ (x-c))) :=
    (measurable_const.mul (hd.smooth.continuous.measurable.comp (measurable_id'.sub_const c))).ennreal_ofReal
  rw [← uniform_shift hd hw _ h.outer, ← uniform_shift hd hw _ h.inner, prod_withDensity (hm _) (hm _),
    labelLaw, labelSquare, h.bump]
  congr 1
  funext z
  exact ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hw.le) (Q.physical.time_nonneg _))

theorem Centered.labels (h : Q.Centered) :
    (labelLaw P.a P.b Q.χ).map (Prod.map exp exp) =
    (volume : Measure (ℝ × ℝ)).withDensity (fun z => ENNReal.ofReal (Q.pairDensity z)) := by
  have := shift_probability Q.physical 0
  have hm (c : ℝ) := (single_smooth Q.physical.time c).continuous.measurable.ennreal_ofReal
  rw [h.log_labels, ← Measure.map_prod_map _ _ continuous_exp.measurable continuous_exp.measurable,
    shift_exp Q.physical.time, shift_exp Q.physical.time, prod_withDensity (hm _) (hm _)]
  change (volume : Measure (ℝ × ℝ)).withDensity _ = _
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (single_nonneg Q.physical.time_nonneg _ _)).symm

end AngularProbe
end UniqueCFT.Selection
end
