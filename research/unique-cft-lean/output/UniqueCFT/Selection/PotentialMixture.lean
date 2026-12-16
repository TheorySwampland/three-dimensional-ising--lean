module

public import UniqueCFT.Selection.PotentialUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integrate a bounded angular reading against the power cutoff
by first evaluating its uniform averages, then mixing those values
against the work density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Real Set Filter

abbrev angleVolume := volume.restrict (Ioc (0:ℝ) 1)

variable {p u : ℝ} {H : ℝ → ℝ}

theorem angularTriangle_integrable (hp : 0 < p) (hp' : p < 1) :
    Integrable (Function.uncurry (angularTriangle p)) (angleVolume.prod angleVolume) := by
  apply (integrable_prod_iff' (angularTriangle_measurable p).aestronglyMeasurable).mpr
  refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun _ hw => (angularTriangle_row hp hw).1,?_⟩
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (powerDensity.angleDensity hp).integrable
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  refine (angularTriangle_row hp hw).2.symm.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  apply (Real.norm_of_nonneg _).symm
  simp only [angularTriangle]
  split
  · exact edgeDensity.nonneg hp hp' hu.1
  exact le_rfl

theorem angularTriangle_column (p : ℝ) (H : ℝ → ℝ) (hu : u ∈ Ioc 0 1) :
    (∫ w, angularTriangle p u w * H w ∂angleVolume) =
      workDensity p u * ∫ w, H (u*w) ∂angleVolume := by
  have he : (fun w => angularTriangle p u w * H w) =
      (Iio u).indicator (fun w => edgeDensity p u * H w) := by
    funext w
    simp only [angularTriangle,indicator,mem_Iio,ite_mul,zero_mul]
  have hs : Ioc 0 1 ∩ Iio u = Ioo 0 u := by
    ext w
    exact ⟨fun hw => ⟨hw.1.1,hw.2⟩,fun hw => ⟨⟨hw.1,hw.2.le.trans hu.2⟩,hw.2⟩⟩
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) H u
  rw [smul_eq_mul,mul_zero,mul_one] at h
  unfold angleVolume
  rw [he,setIntegral_indicator measurableSet_Iio,hs,←integral_Ioc_eq_integral_Ioo,
    integral_const_mul,←intervalIntegral.integral_of_le hu.1.le,
    ←intervalIntegral.integral_of_le zero_le_one,←h,edgeDensity]
  have := hu.1
  field_simp

theorem AngleReading.mixture (h : AngleReading H) (hp : 0 < p) (hp' : p < 1) :
    Integrable (fun u => workDensity p u * ∫ w, H (u*w) ∂angleVolume) angleVolume ∧
    (∫ w, powerDensity p w * H w ∂angleVolume) =
      ∫ u, workDensity p u * (∫ w, H (u*w) ∂angleVolume) ∂angleVolume := by
  obtain ⟨B,hB⟩ := h.bounded
  let f (u w : ℝ) := angularTriangle p u w * H w
  have hi : Integrable (Function.uncurry f) (angleVolume.prod angleVolume) := by
    apply (angularTriangle_integrable hp hp').mul_bdd
      (h.measurable.comp measurable_snd).aestronglyMeasurable (c := B)
    have he : ∀ᵐ w ∂angleVolume, w ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae he] with z hz
    exact (Real.norm_eq_abs _).le.trans (hB _ hz)
  have he : (fun u => ∫ w, f u w ∂angleVolume) =ᵐ[angleVolume]
      (fun u => workDensity p u * ∫ w, H (u*w) ∂angleVolume) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hu => angularTriangle_column p H hu
  refine ⟨hi.integral_prod_left.congr he,?_⟩
  refine Eq.trans ?_ ((integral_integral_swap hi).symm.trans (integral_congr_ae he))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  unfold f
  rw [integral_mul_const,(angularTriangle_row hp hw).2]

end UniqueCFT.Selection
end
