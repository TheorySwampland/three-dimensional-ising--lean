module

public import NonzeroQFT.SpectralYukawaTransverse
public import NonzeroQFT.SpectralYukawaMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic

/-! Uniform Fourier decay for the Yukawa-regularized correlations in (A6). -/

@[expose] public section

noncomputable section

namespace NonzeroQFT

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The physical transverse Fourier transform uses the phase `exp (-i ⟪p,y⟫)`. -/
def yukawaCorrelationFourier (C : ℝ → EuclideanSpace ℝ (Fin 2) → V)
    (m t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : V :=
  ∫ y, Complex.exp ((-inner ℝ p y : ℝ) * Complex.I) • (yukawaSlice m t y • C t y)

theorem norm_yukawaCorrelationFourier_le (C : ℝ → EuclideanSpace ℝ (Fin 2) → V)
    {m K : ℝ} (hm : 0 < m) (hC : ∀ t y, ‖C t y‖ ≤ K) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖yukawaCorrelationFourier C m t p‖ ≤ K / (2 * m) * Real.exp (-m * |t|) := by
  have hnorm (y : EuclideanSpace ℝ (Fin 2)) :
      ‖Complex.exp ((-inner ℝ p y : ℝ) * Complex.I) • (yukawaSlice m t y • C t y)‖ ≤
      K * yukawaSlice m t y := by
    rw [norm_smul, norm_smul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (yukawaSlice_nonneg m t y)]
    simpa only [mul_comm K] using mul_le_mul_of_nonneg_left (hC t y) (yukawaSlice_nonneg m t y)
  have hi := (integrable_yukawaSlice hm t).const_mul K
  unfold yukawaCorrelationFourier
  exact (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hnorm)).trans_eq (by
    rw [integral_const_mul, integral_yukawaSlice hm t]
    ring)

theorem continuous_yukawaCorrelationFourier (C : ℝ → EuclideanSpace ℝ (Fin 2) → V)
    {m K : ℝ} (hm : 0 < m) (hC : ∀ t y, ‖C t y‖ ≤ K)
    (hcont : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) => C q.1 q.2) :
    Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) => yukawaCorrelationFourier C m q.1 q.2 := by
  have hK : 0 ≤ K := (norm_nonneg (C 0 0)).trans (hC 0 0)
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume, y ≠ 0 := by simp [ae_iff]
  apply continuous_of_dominated (bound := fun y => K * yukawaSlice m 0 y)
  · intro q
    have hphase : Continuous fun y : EuclideanSpace ℝ (Fin 2) =>
        Complex.exp ((-inner ℝ q.2 y : ℝ) * Complex.I) := by fun_prop
    exact hphase.aestronglyMeasurable.smul ((measurable_yukawaSlice m q.1).aestronglyMeasurable.smul
      (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · intro q
    filter_upwards [hae] with y hy
    rw [norm_smul, norm_smul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (yukawaSlice_nonneg m q.1 y)]
    calc
      _ ≤ yukawaSlice m q.1 y * K :=
        mul_le_mul_of_nonneg_left (hC q.1 y) (yukawaSlice_nonneg m q.1 y)
      _ ≤ _ := by
        rw [mul_comm (yukawaSlice m q.1 y)]
        exact mul_le_mul_of_nonneg_left (yukawaSlice_le_zero_time hm.le q.1 hy) hK
  · exact (integrable_yukawaSlice hm 0).const_mul K
  · filter_upwards [hae] with y hy
    have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hr : ∀ q : ℝ × EuclideanSpace ℝ (Fin 2), 0 < Real.sqrt (q.1 ^ 2 + ‖y‖ ^ 2) := by
      intro q
      exact Real.sqrt_pos.2 (by positivity)
    have hslice : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) => yukawaSlice m q.1 y := by
      unfold yukawaSlice
      apply Continuous.div (by fun_prop) (by fun_prop)
      intro q
      have := hr q
      positivity
    have hphase : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        Complex.exp ((-inner ℝ q.2 y : ℝ) * Complex.I) := by fun_prop
    exact hphase.smul (hslice.smul (hcont.comp (continuous_fst.prodMk continuous_const)))

/-- Swapping the mass and the delay turns the shell density into a Yukawa slice. -/
theorem yukawaShellWeight_eq_slice (m A : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    yukawaShellWeight m A k = (2 * Real.pi)⁻¹ * yukawaSlice A m k := by
  rw [yukawaShellWeight, yukawaSlice, yukawaEnergy, add_comm (‖k‖ ^ 2)]
  ring

theorem integrable_yukawaShellWeight (m : ℝ) {A : ℝ} (hA : 0 < A) :
    Integrable (yukawaShellWeight m A) := by
  rw [show yukawaShellWeight m A = _ from funext (yukawaShellWeight_eq_slice m A)]
  exact (integrable_yukawaSlice hA m).const_mul ((2 * Real.pi)⁻¹)

theorem isFiniteMeasure_yukawaShellMeasure (m : ℝ) {A : ℝ} (hA : 0 < A) :
    IsFiniteMeasure (yukawaShellMeasure m A) := by
  unfold yukawaShellMeasure
  have h : IsFiniteMeasure (volume.withDensity fun k =>
      ENNReal.ofReal (yukawaShellWeight m A k)) :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt
        (integrable_yukawaShellWeight m hA).2⟩
  exact Measure.isFiniteMeasure_map _ _

end NonzeroQFT
