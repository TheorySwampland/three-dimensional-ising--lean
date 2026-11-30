module

public import NonzeroQFT.SpectralYukawaHeatWeight
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transverse Fourier transform of the Yukawa kernel

In two transverse dimensions, a superposition of normalized planar heat
kernels gives the exact mass-shell multiplier in (A15) of the rotation audit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonzeroQFT

private def yukawaHeatIntegrand (m t : ℝ) (p : EuclideanSpace ℝ (Fin 2))
    (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (((-inner ℝ p y : ℝ) : ℂ) * Complex.I) *
    ((yukawaHeatWeight m t s * heatPlane s y : ℝ) : ℂ)

private theorem norm_yukawaHeatIntegrand (m t : ℝ) (p : EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖yukawaHeatIntegrand m t p s y‖ = yukawaHeatWeight m t s * heatPlane s y := by
  rw [yukawaHeatIntegrand, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg]
  unfold yukawaHeatWeight heatPlane
  positivity

private theorem integrable_yukawaHeatIntegrand {m : ℝ} (hm : 0 < m) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Integrable (Function.uncurry (yukawaHeatIntegrand m t p)) ((volume.restrict (Ioi 0)).prod volume) := by
  have hmeas : Measurable (Function.uncurry (yukawaHeatIntegrand m t p)) := by
    unfold Function.uncurry yukawaHeatIntegrand yukawaHeatWeight heatPlane
    fun_prop
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    refine ((integrable_heatPlane s hs).const_mul (yukawaHeatWeight m t s)).mono' ?_ ?_
    · exact (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact ae_of_all _ fun y => (norm_yukawaHeatIntegrand m t p hs y).le
  · refine (integrableOn_yukawaHeatWeight hm t).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [Function.uncurry_apply_pair, norm_yukawaHeatIntegrand m t p hs, integral_const_mul,
      integral_heatPlane s hs, mul_one]

/-- The transverse Fourier transform of the three-dimensional Yukawa kernel,
with physical momentum and no dimension factors in the forward transform. -/
theorem integral_yukawaSlice_fourier {m : ℝ} (hm : 0 < m) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (∫ y, Complex.exp (((-inner ℝ p y : ℝ) : ℂ) * Complex.I) * (yukawaSlice m t y : ℂ)) =
      ((Real.exp (-|t| * Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) /
        (2 * Real.sqrt (m ^ 2 + ‖p‖ ^ 2)) : ℝ) : ℂ) := by
  calc
    _ = ∫ y, ∫ s in Ioi 0, yukawaHeatIntegrand m t p s y := by
      apply integral_congr_ae
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 2)))] with y hy
      have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
      simp only [yukawaHeatIntegrand, integral_const_mul, integral_complex_ofReal,
        integral_yukawaHeatWeight_mul_heatPlane hm t y (by positivity)]
    _ = ∫ s in Ioi 0, ∫ y, yukawaHeatIntegrand m t p s y :=
      (integral_integral_swap (integrable_yukawaHeatIntegrand hm t p)).symm
    _ = ((∫ s in Ioi 0, yukawaHeatWeight m t s * Real.exp (-s * ‖p‖ ^ 2) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hprod (y : EuclideanSpace ℝ (Fin 2)) :
          yukawaHeatIntegrand m t p s y = (yukawaHeatWeight m t s : ℂ) *
            (Complex.exp (-(inner ℝ p y : ℂ) * Complex.I) * (heatPlane s y : ℂ)) := by
        simp only [yukawaHeatIntegrand, Complex.ofReal_neg, Complex.ofReal_mul]
        ring
      simp only [hprod, integral_const_mul, integral_heatPlane_fourier s hs p, Complex.ofReal_mul]
    _ = _ := by rw [integral_yukawaHeatWeight_mul_exp hm t p]

end NonzeroQFT
