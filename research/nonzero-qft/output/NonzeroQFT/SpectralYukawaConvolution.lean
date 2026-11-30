module

public import NonzeroQFT.SpectralYukawa
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A joint Fourier–Laplace transform and the transverse fibers of convolution with the
positive Yukawa shell. The forward transverse Fourier phase in (A6) pairs with the
positive phase in the spectral kernel. -/

@[expose] public section

noncomputable section

namespace NonzeroQFT

open MeasureTheory Set
open scoped ENNReal

/-- Kernel of the joint transform of energy and transverse momentum. -/
def spectralFourierLaplaceKernel (t : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp ((-(t * q.1) : ℝ) + Complex.I * (inner ℝ q.2 y : ℝ))

/-- The joint transform integrated against a scalar positive spectral measure. -/
def spectralFourierLaplace (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ q, spectralFourierLaplaceKernel t y q ∂μ

@[fun_prop] theorem continuous_spectralFourierLaplaceKernel (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : Continuous (spectralFourierLaplaceKernel t y) := by
  unfold spectralFourierLaplaceKernel
  fun_prop

theorem norm_spectralFourierLaplaceKernel (t : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ‖spectralFourierLaplaceKernel t y q‖ = Real.exp (-(t * q.1)) := by
  simp [spectralFourierLaplaceKernel, Complex.norm_exp, Complex.mul_re]

theorem spectralFourierLaplaceKernel_add (t : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (q r : ℝ × EuclideanSpace ℝ (Fin 2)) :
    spectralFourierLaplaceKernel t y (q + r) =
      spectralFourierLaplaceKernel t y q * spectralFourierLaplaceKernel t y r := by
  rw [spectralFourierLaplaceKernel, spectralFourierLaplaceKernel, spectralFourierLaplaceKernel,
    ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, inner_add_left, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_add]
  ring

theorem spectralFourierLaplace_conv {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : ∀ᵐ q ∂μ, 0 ≤ q.1)
    (hν : ∀ᵐ q ∂ν, 0 ≤ q.1) {t : ℝ} (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin 2)) :
    spectralFourierLaplace (μ ∗ ν) t y =
      spectralFourierLaplace μ t y * spectralFourierLaplace ν t y := by
  have hadd : Measurable fun q : (ℝ × EuclideanSpace ℝ (Fin 2)) ×
      (ℝ × EuclideanSpace ℝ (Fin 2)) => q.1 + q.2 := by fun_prop
  have hfin : IsFiniteMeasure (μ ∗ ν) := (μ.prod ν).isFiniteMeasure_map _
  have hae : ∀ᵐ q ∂μ ∗ ν, 0 ≤ q.1 := by
    rw [Measure.conv, ae_map_iff hadd.aemeasurable (measurableSet_le measurable_const measurable_fst)]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (measurable_fst.comp hadd))).2
    exact hμ.mono fun q hq => hν.mono fun r hr => add_nonneg hq hr
  have hint : Integrable (spectralFourierLaplaceKernel t y) (μ ∗ ν) := by
    apply (integrable_const (1 : ℝ)).mono'
      (continuous_spectralFourierLaplaceKernel t y).aestronglyMeasurable
    refine hae.mono fun q hq => ?_
    rw [norm_spectralFourierLaplaceKernel]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hq))
  unfold spectralFourierLaplace
  rw [integral_conv hint]
  simp_rw [spectralFourierLaplaceKernel_add, integral_const_mul]
  exact integral_mul_const _ _

/-- For given output momentum, shift the shell by each input point and retain its
energy coordinate. The weight uses the momentum difference. -/
def yukawaShellFiber (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) (m A : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Measure ℝ :=
  (μ.withDensity fun q => ENNReal.ofReal (yukawaShellWeight m A (p - q.2))).map
    (fun q => q.1 + yukawaEnergy m (p - q.2))

private theorem measurable_yukawaShellWeight_ofReal {m : ℝ} (hm : 0 < m) (A : ℝ) :
    Measurable fun p => ENNReal.ofReal (yukawaShellWeight m A p) :=
  (continuous_yukawaShellWeight hm A).measurable.ennreal_ofReal

theorem lintegral_yukawaShellFiber (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2)))
    {m : ℝ} (hm : 0 < m) (A : ℝ) (p : EuclideanSpace ℝ (Fin 2))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ E, f E ∂yukawaShellFiber μ m A p) =
      ∫⁻ q, ENNReal.ofReal (yukawaShellWeight m A (p - q.2)) *
        f (q.1 + yukawaEnergy m (p - q.2)) ∂μ := by
  have hmap : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      q.1 + yukawaEnergy m (p - q.2)) :=
    measurable_fst.add ((continuous_yukawaEnergy m).measurable.comp
      (measurable_const.sub measurable_snd))
  rw [yukawaShellFiber, lintegral_map hf hmap]
  exact lintegral_withDensity_eq_lintegral_mul μ
    ((measurable_yukawaShellWeight_ofReal hm A).comp (measurable_const.sub measurable_snd)) (hf.comp hmap)

/-- The translated-shell fiber is finite at each momentum, including momenta at
which the unregularized measure may have atoms. -/
theorem isFiniteMeasure_yukawaShellFiber
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {m A : ℝ} (hm : 0 < m) (hA : 0 ≤ A) (p : EuclideanSpace ℝ (Fin 2)) :
    IsFiniteMeasure (yukawaShellFiber μ m A p) := by
  constructor
  rw [← lintegral_one, lintegral_yukawaShellFiber μ hm A p measurable_const]
  simp only [mul_one]
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 * m * (2 * Real.pi) ^ 2)⁻¹)
  calc
    _ ≤ ∫⁻ _q : ℝ × EuclideanSpace ℝ (Fin 2), c ∂μ :=
      lintegral_mono fun q => ENNReal.ofReal_le_ofReal (yukawaShellWeight_le hm hA (p - q.2))
    _ < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)

/-- The convolution disintegrates over transverse Lebesgue measure with the explicit
shifted-shell fibers. -/
theorem lintegral_conv_yukawaShellFiber
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) [SFinite μ]
    {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {f : (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f q ∂(μ ∗ yukawaShellMeasure m A)) =
      ∫⁻ p, ∫⁻ E, f (E, p) ∂yukawaShellFiber μ m A p := by
  have := isFiniteMeasure_yukawaShellMeasure m hA
  rw [Measure.lintegral_conv hf]
  let F (q : ℝ × EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :=
    ENNReal.ofReal (yukawaShellWeight m A (p - q.2)) *
      f (q.1 + yukawaEnergy m (p - q.2), p)
  have hF : Measurable (Function.uncurry F) := by
    dsimp [Function.uncurry, F]
    have hd : Measurable fun x : (ℝ × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) => x.2 - x.1.2 :=
      measurable_snd.sub measurable_fst.snd
    exact ((measurable_yukawaShellWeight_ofReal hm A).comp hd).mul
      (hf.comp ((measurable_fst.fst.add ((continuous_yukawaEnergy m).measurable.comp hd)).prodMk
        measurable_snd))
  have hfiber : (∫⁻ p, ∫⁻ E, f (E, p) ∂yukawaShellFiber μ m A p) =
      ∫⁻ p, ∫⁻ q, F q p ∂μ := by
    apply lintegral_congr
    intro p
    exact lintegral_yukawaShellFiber μ hm A p (hf.comp (measurable_id.prodMk measurable_const))
  rw [hfiber, ← lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr
  intro q
  have hgraph : Measurable fun k : EuclideanSpace ℝ (Fin 2) => (yukawaEnergy m k, k) :=
    (continuous_yukawaEnergy m).measurable.prodMk measurable_id
  have ha : Measurable fun r => f (q + r) := hf.comp (measurable_const.add measurable_id)
  rw [yukawaShellMeasure, lintegral_map ha hgraph]
  have ha' : Measurable fun k : EuclideanSpace ℝ (Fin 2) => f (q + (yukawaEnergy m k, k)) :=
    ha.comp hgraph
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_yukawaShellWeight_ofReal hm A) ha']
  rw [← lintegral_add_left_eq_self (F q) q.2]
  apply lintegral_congr
  intro k
  rcases q with ⟨E, q⟩
  simp [F]

/-- On nonnegative input energies, the regularized fiber has energy at least the mass. -/
theorem ae_yukawaShellFiber_energy_ge
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))} (hμ : ∀ᵐ q ∂μ, 0 ≤ q.1)
    {m : ℝ} (hm : 0 < m) (A : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ E ∂yukawaShellFiber μ m A p, m ≤ E := by
  have hmap : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      q.1 + yukawaEnergy m (p - q.2)) :=
    measurable_fst.add ((continuous_yukawaEnergy m).measurable.comp
      (measurable_const.sub measurable_snd))
  rw [yukawaShellFiber, ae_map_iff hmap.aemeasurable (measurableSet_Ici (a := m))]
  filter_upwards [(withDensity_absolutelyContinuous μ _).ae_le hμ] with q hq
  have he : m ≤ yukawaEnergy m (p - q.2) := by
    simpa only [abs_of_pos hm] using abs_le_yukawaEnergy m (p - q.2)
  exact he.trans (le_add_of_nonneg_left hq)

/-- A fiberwise spectral bound gives the same almost-everywhere bound for the
joint convolved measure. -/
theorem ae_conv_yukawaShellMeasure_of_ae_fiber
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) [SFinite μ]
    {m A : ℝ} (hm : 0 < m) (hA : 0 < A)
    {s : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hs : MeasurableSet s)
    (h : ∀ p, ∀ᵐ E ∂yukawaShellFiber μ m A p, (E, p) ∈ s) :
    s ∈ ae (μ ∗ yukawaShellMeasure m A) := by
  have hi : Measurable (sᶜ.indicator (1 : (ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞)) :=
    measurable_const.indicator hs.compl
  rw [mem_ae_iff, ← lintegral_indicator_one hs.compl,
    lintegral_conv_yukawaShellFiber μ hm hA hi]
  have hzero (p : EuclideanSpace ℝ (Fin 2)) :
      (∫⁻ E, sᶜ.indicator 1 (E, p) ∂yukawaShellFiber μ m A p) = 0 := by
    rw [← lintegral_zero]
    exact lintegral_congr_ae ((h p).mono fun E hE => indicator_of_notMem
      (show (E, p) ∉ sᶜ from notMem_compl_iff.mpr hE) _)
  simp [hzero]

end NonzeroQFT
