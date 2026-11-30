module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint measurability of Fourier integrals along the horizontal slices of a plane. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped FourierTransform

namespace NonzeroQFT.SpectralWedge

/-- The partial Fourier transform is measurable jointly in frequency and the fixed coordinate. -/
theorem measurable_fourier_slice {f : ℝ × ℝ → ℂ} (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ => 𝓕 (fun t : ℝ => f (t, p.2)) p.1) := by
  simp_rw [Real.fourier_real_eq, Circle.smul_def, smul_eq_mul]
  have hphase : Measurable (fun z : (ℝ × ℝ) × ℝ => (𝐞 (-(z.2 * z.1.1)) : ℂ)) := by
    simp only [Real.fourierChar_apply]
    fun_prop
  have hvalue : Measurable (fun z : (ℝ × ℝ) × ℝ => f (z.2, z.1.2)) :=
    hf.comp (by fun_prop)
  exact ((hphase.mul hvalue).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))).measurable

/-- Applying a measurable Fourier multiplier to horizontal slices gives a measurable inverse
Fourier integral on the plane. -/
theorem measurable_fourierInv_weighted_slice {f : ℝ × ℝ → ℂ} (hf : Measurable f)
    {m : ℝ → ℂ} (hm : Measurable m) :
    Measurable (fun p : ℝ × ℝ =>
      𝓕⁻ (fun ξ : ℝ => m ξ * 𝓕 (fun t : ℝ => f (t, p.2)) ξ) p.1) := by
  simp_rw [Real.fourierInv_eq, Real.inner_apply, Circle.smul_def, smul_eq_mul]
  have hphase : Measurable (fun z : (ℝ × ℝ) × ℝ => (𝐞 (z.2 * z.1.1) : ℂ)) := by
    simp only [Real.fourierChar_apply]
    fun_prop
  have hcoord : Measurable (fun z : (ℝ × ℝ) × ℝ => (z.2, z.1.2)) := by fun_prop
  have hslice : Measurable (fun z : (ℝ × ℝ) × ℝ => 𝓕 (fun t : ℝ => f (t, z.1.2)) z.2) :=
    (measurable_fourier_slice hf).comp hcoord
  have hkernel := hphase.mul ((hm.comp measurable_snd).mul hslice)
  exact (hkernel.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

/-- The inverse-slice construction also preserves almost-everywhere strong measurability. -/
theorem aestronglyMeasurable_fourierInv_weighted_slice {f : ℝ × ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) {m : ℝ → ℂ} (hm : Measurable m) :
    AEStronglyMeasurable (fun p : ℝ × ℝ =>
      𝓕⁻ (fun ξ : ℝ => m ξ * 𝓕 (fun t : ℝ => f (t, p.2)) ξ) p.1) volume := by
  have hmeas := measurable_fourierInv_weighted_slice hf.stronglyMeasurable_mk.measurable hm
  refine hmeas.aestronglyMeasurable.congr ?_
  let μ : Measure ℝ := volume
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hslice : ∀ᵐ y ∂μ, (fun t : ℝ => f (t, y)) =ᵐ[μ] (fun t : ℝ => hf.mk f (t, y)) :=
    Measure.ae_ae_of_ae_prod (hswap.ae hf.ae_eq_mk)
  change ∀ᵐ p ∂μ.prod μ, _
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hslice] with p hp
  apply Real.fourierInv_congr_ae
  exact ae_of_all _ fun ξ => congrArg (fun v : ℂ => m ξ * v) (Real.fourier_congr_ae hp ξ).symm

end NonzeroQFT.SpectralWedge
