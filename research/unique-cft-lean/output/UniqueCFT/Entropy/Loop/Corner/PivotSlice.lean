module

public import UniqueCFT.Entropy.Loop.Corner.Pivot
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A monotone sweep of height with speed at least T/4 recovers
the parameter integral from a vertical slice, uniformly in the
horizontal coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open Real Set MeasureTheory

variable {T M : ℝ} {f d F : ℝ → ℝ}

theorem slice_le (hT : 0 < T) (hc : ContinuousOn f (Icc 0 (π/2)))
    (hf : StrictMonoOn f (Icc 0 (π/2)))
    (hd : ∀ β ∈ Ioo 0 (π/2), HasDerivAt f (d β) β)
    (hl : ∀ β ∈ Ioo 0 (π/2), T/4 ≤ d β)
    (hm : Measurable F) (hp : ∀ y, 0 ≤ F y) (hb : ∀ y, F y ≤ M) :
    (∫ β in Ioo 0 (π/2), F (f β)) ≤ 4/T * ∫ y in Ico (f 0) (f (π/2)), F y := by
  have hj : ∀ β ∈ Ioo 0 (π/2), HasDerivWithinAt f (d β) (Ioo 0 (π/2)) β :=
    fun β hβ => (hd β hβ).hasDerivWithinAt
  have hx := hf.injOn.mono Ioo_subset_Icc_self
  have he := hc.image_Ioo_of_strictMonoOn pi_div_two_pos.le hf
  have hi : IntegrableOn F (f '' Ioo 0 (π/2)) := by
    rw [he]
    exact Integrable.of_bound hm.aestronglyMeasurable M (.of_forall fun y => by
      rw [Real.norm_of_nonneg (hp y)]
      exact hb y)
  have hu := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hj hx F).mp hi
  have hm' := hc.mono (Ioo_subset_Icc_self : Ioo 0 (π/2) ⊆ Icc 0 (π/2))
  have hi' : IntegrableOn (fun β => F (f β)) (Ioo 0 (π/2)) :=
    Integrable.of_bound (hm.comp_aemeasurable
      (hm'.aemeasurable measurableSet_Ioo)).aestronglyMeasurable M (.of_forall fun β => by
        rw [Real.norm_of_nonneg (hp (f β))]
        exact hb _)
  rw [integral_Ico_eq_integral_Ioo,← he,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hj hx F,← integral_const_mul]
  refine integral_mono_ae hi' (Integrable.const_mul hu (4/T)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with β hβ
  rw [smul_eq_mul,← mul_assoc]
  apply le_mul_of_one_le_left (hp _)
  rw [div_mul_eq_mul_div,one_le_div hT]
  linarith only [hl β hβ,le_abs_self (d β)]

theorem vertical_indicator {b t : ℝ → ℝ} {x : ℝ} (hx : |x| < T) (G : ℂ → ℝ) :
    (∫ y : ℝ, (added T b t).indicator G (Complex.mk x y)) =
      ∫ y in Ico (b x) (t x), G (Complex.mk x y) := by
  rw [← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with y
  have hh : 0 < room T x := sub_pos.mpr hx
  have he : Complex.mk x y ∈ added T b t ↔ y ∈ Ico (b x) (t x) :=
    ⟨fun hu => hu.2,fun hu => ⟨hh,hu⟩⟩
  simp only [Set.indicator,he]

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
