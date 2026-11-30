module

public import NonzeroQFT.SpectralYukawaConvolution
import NonzeroQFT.SpectralYukawaFourier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The physical Fourier transform of a positive delayed spectral coefficient
times Yukawa is the Laplace transform of the translated-shell fiber. -/

@[expose] public section

noncomputable section

namespace NonzeroQFT

open MeasureTheory

private def yukawaFiberIntegrand (m A t : ℝ) (p y : EuclideanSpace ℝ (Fin 2))
    (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.exp (((-inner ℝ p y : ℝ) : ℂ) * Complex.I) * (yukawaSlice m (A + t) y : ℂ)) *
    spectralFourierLaplaceKernel t y q

private theorem integrable_yukawaFiberIntegrand
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, 0 ≤ q.1) {m : ℝ} (hm : 0 < m) (A : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (p : EuclideanSpace ℝ (Fin 2)) :
    Integrable (Function.uncurry (yukawaFiberIntegrand m A t p)) (volume.prod μ) := by
  have hmeas : Measurable (Function.uncurry (yukawaFiberIntegrand m A t p)) := by
    unfold Function.uncurry yukawaFiberIntegrand yukawaSlice spectralFourierLaplaceKernel
    fun_prop
  apply ((integrable_yukawaSlice hm (A + t)).mul_prod (integrable_const (1 : ℝ))).mono'
    hmeas.aestronglyMeasurable
  have hae : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).prod μ, 0 ≤ z.2.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_snd.fst)).2
      (Filter.Eventually.of_forall fun _ => hμ)
  filter_upwards [hae] with z hz
  change ‖yukawaFiberIntegrand m A t p z.1 z.2‖ ≤ yukawaSlice m (A + t) z.1 * 1
  simp only [yukawaFiberIntegrand, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (yukawaSlice_nonneg _ _ _), norm_spectralFourierLaplaceKernel, mul_one]
  exact mul_le_of_le_one_right (yukawaSlice_nonneg _ _ _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hz)))

private theorem integral_yukawaFiberIntegrand {m A t : ℝ} (hm : 0 < m) (hA : 0 ≤ A + t)
    (p : EuclideanSpace ℝ (Fin 2)) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (∫ y, yukawaFiberIntegrand m A t p y q) =
      ((2 * Real.pi) ^ 2 *
        (yukawaShellWeight m A (p - q.2) *
          Real.exp (-t * (q.1 + yukawaEnergy m (p - q.2)))) : ℝ) := by
  have hform (y : EuclideanSpace ℝ (Fin 2)) :
      yukawaFiberIntegrand m A t p y q =
        (Real.exp (-(t * q.1)) : ℂ) *
          (Complex.exp (((-inner ℝ (p - q.2) y : ℝ) : ℂ) * Complex.I) *
            (yukawaSlice m (A + t) y : ℂ)) := by
    unfold yukawaFiberIntegrand spectralFourierLaplaceKernel
    rw [Complex.exp_add, Complex.ofReal_exp]
    simp only [inner_sub_left, Complex.ofReal_neg, Complex.ofReal_sub, neg_sub]
    rw [show (↑(inner ℝ q.2 y) - ↑(inner ℝ p y)) * Complex.I =
      (-(inner ℝ p y : ℂ)) * Complex.I + Complex.I * (inner ℝ q.2 y : ℂ) by ring,
      Complex.exp_add]
    ring
  simp_rw [hform, integral_const_mul]
  rw [integral_yukawaSlice_fourier hm, abs_of_nonneg hA, ← Complex.ofReal_mul]
  congr 1
  have henergy : Real.sqrt (m ^ 2 + ‖p - q.2‖ ^ 2) = yukawaEnergy m (p - q.2) := by
    simp [yukawaEnergy, add_comm]
  rw [henergy, yukawaShellWeight]
  let w := yukawaEnergy m (p - q.2)
  have hne : w ≠ 0 := (yukawaEnergy_pos hm (p - q.2)).ne'
  calc
    _ = (Real.exp (-(t * q.1)) * Real.exp (-(A + t) * w)) / (2 * w) := by ring
    _ = (Real.exp (-A * w) * Real.exp (-t * (q.1 + w))) / (2 * w) := by
      rw [← Real.exp_add, ← Real.exp_add]
      rw [show -(t * q.1) + -(A + t) * w = -A * w + -t * (q.1 + w) by ring]
    _ = _ := by
      change _ = (2 * Real.pi) ^ 2 *
        (Real.exp (-A * w) / (2 * w * (2 * Real.pi) ^ 2) * Real.exp (-t * (q.1 + w)))
      field_simp [Real.pi_ne_zero, hne]

/-- In the audit's physical Fourier convention the partial transform is
`(2π)²` times the Laplace transform of the fiber relative to Lebesgue measure.
The factor comes from the inverse transform in the definition of the shell. -/
theorem yukawaCorrelationFourier_spectralFourierLaplace
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, 0 ≤ q.1) {m A : ℝ} (hm : 0 < m) (hA : 0 ≤ A)
    {t : ℝ} (ht : 0 ≤ t) (p : EuclideanSpace ℝ (Fin 2)) :
    yukawaCorrelationFourier (fun s y => spectralFourierLaplace μ (s - A) y) m (A + t) p =
      (((2 * Real.pi) ^ 2 *
        (∫ E, Real.exp (-t * E) ∂yukawaShellFiber μ m A p)) : ℝ) := by
  have hE : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      q.1 + yukawaEnergy m (p - q.2)) :=
    measurable_fst.add ((continuous_yukawaEnergy m).measurable.comp
      (measurable_const.sub measurable_snd))
  have hweight : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      ENNReal.ofReal (yukawaShellWeight m A (p - q.2)) :=
    Measurable.ennreal_ofReal
      ((continuous_yukawaShellWeight hm A).measurable.comp (measurable_const.sub measurable_snd))
  have hlap : (∫ E, Real.exp (-t * E) ∂yukawaShellFiber μ m A p) =
      ∫ q, yukawaShellWeight m A (p - q.2) *
        Real.exp (-t * (q.1 + yukawaEnergy m (p - q.2))) ∂μ := by
    rw [yukawaShellFiber, integral_map hE.aemeasurable (by fun_prop)]
    have hLT : ∀ᵐ q ∂μ, ENNReal.ofReal (yukawaShellWeight m A (p - q.2)) < ⊤ :=
      Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hweight hLT]
    simp only [ENNReal.toReal_ofReal (yukawaShellWeight_pos hm A _).le, smul_eq_mul]
  unfold yukawaCorrelationFourier
  simp only [add_sub_cancel_left]
  calc
    _ = ∫ y : EuclideanSpace ℝ (Fin 2), ∫ q, yukawaFiberIntegrand m A t p y q ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simp [spectralFourierLaplace, yukawaFiberIntegrand, integral_const_mul, smul_eq_mul,
          Complex.real_smul, mul_assoc]
    _ = ∫ q, (∫ y, yukawaFiberIntegrand m A t p y q) ∂μ :=
      integral_integral_swap (integrable_yukawaFiberIntegrand hμ hm A ht p)
    _ = _ := by
      simp_rw [integral_yukawaFiberIntegrand hm (add_nonneg hA ht) p]
      rw [integral_complex_ofReal, integral_const_mul, ← hlap]

end NonzeroQFT
