module

public import NonzeroQFT.SpectralJumpPolarizationTrace
public import NonzeroQFT.SpectralYukawaFiberFourier
public import NonzeroQFT.SpectralBranchYukawa

/-!
# Support of the positive Yukawa shell fibers

The positive joint measures of the original and reflected coefficient vectors
give the two delayed time tails. In the physical Fourier convention their
Laplace measures are the shell fibers multiplied by `(2π)²`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set NonzeroQFT
open scoped NNReal ENNReal BigOperators

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

local notation "P" => EuclideanSpace ℝ (Fin 2)

private def shellFourierNormalization : ℝ≥0 :=
  ⟨(2 * Real.pi) ^ 2, sq_nonneg _⟩

private theorem shellFourierNormalization_ne_zero : shellFourierNormalization ≠ 0 := by
  intro h
  have hpos : 0 < (shellFourierNormalization : ℝ) := by
    change 0 < (2 * Real.pi) ^ 2
    positivity
  rw [h, NNReal.coe_zero] at hpos
  exact (lt_irrefl _ hpos)

private def physicalYukawaFiber (μ : FiniteMeasure (ℝ × P)) {m A : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (p : P) : FiniteMeasure ℝ :=
  shellFourierNormalization •
    ⟨yukawaShellFiber μ.toMeasure m A p, isFiniteMeasure_yukawaShellFiber _ hm hA p⟩

private theorem ae_physicalYukawaFiber_energy_ge (μ : FiniteMeasure (ℝ × P))
    (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) {m A : ℝ} (hm : 0 < m) (hA : 0 ≤ A) (p : P) :
    ∀ᵐ E ∂(physicalYukawaFiber μ hm hA p).toMeasure, m ≤ E := by
  exact Measure.ae_smul_measure (ae_yukawaShellFiber_energy_ge hμ hm A p)
    shellFourierNormalization

private theorem support_yukawaShellFiber_of_physicalYukawaFiber
    (μ : FiniteMeasure (ℝ × P)) {m A b : ℝ} (hm : 0 < m) (hA : 0 ≤ A) (p : P)
    (h : (physicalYukawaFiber μ hm hA p).toMeasure.support ⊆ Ici b) :
    (yukawaShellFiber μ.toMeasure m A p).support ⊆ Ici b := by
  let ρ := (physicalYukawaFiber μ hm hA p).toMeasure
  have hmem : ∀ᵐ E ∂ρ, E ∈ ρ.support := Measure.support_mem_ae
  have hae : ∀ᵐ E ∂ρ, b ≤ E := hmem.mono fun _ hE => h hE
  have hs : (↑shellFourierNormalization : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast shellFourierNormalization_ne_zero
  change ∀ᵐ E ∂(↑shellFourierNormalization : ℝ≥0∞) • yukawaShellFiber μ.toMeasure m A p,
    b ≤ E at hae
  rw [Measure.ae_ennreal_smul_measure_eq hs] at hae
  exact Measure.support_subset_of_isClosed isClosed_Ici hae

private theorem yukawaFourier_polarization {G : Type*} [Fintype G]
    (C : ℝ → P → G → G → ℂ) {B m : ℝ} (hm : 0 < m)
    (hbound : ∀ t y i j, ‖C t y i j‖ ≤ B)
    (hcont : ∀ i j, Continuous (fun x : ℝ × P => C x.1 x.2 i j))
    (d : G → ℂ) (t : ℝ) (p : P) :
    yukawaCorrelationFourier (fun s y => spectralPolarization d (C s y)) m t p =
      spectralPolarization d (fun i j => yukawaCorrelationFourier (fun s y => C s y i j) m t p) := by
  let w (y : P) : ℂ :=
    Complex.exp ((-inner ℝ p y : ℝ) * Complex.I) * (yukawaSlice m t y : ℂ)
  have hint (i j : G) : Integrable (fun y => w y * C t y i j) := by
    have hc : Continuous (fun y => C t y i j) :=
      (hcont i j).comp (continuous_const.prodMk continuous_id)
    have hw : Measurable w := by
      unfold w yukawaSlice
      fun_prop
    refine ((integrable_yukawaSlice hm t).mul_const B).mono'
      (hw.mul hc.measurable).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [norm_mul, show ‖w y‖ = yukawaSlice m t y by
      unfold w
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (yukawaSlice_nonneg m t y)]]
    exact mul_le_mul_of_nonneg_left (hbound t y i j) (yukawaSlice_nonneg m t y)
  simp only [yukawaCorrelationFourier, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  change (∫ y, w y * spectralPolarization d (C t y)) =
    spectralPolarization d (fun i j => ∫ y, w y * C t y i j)
  unfold spectralPolarization
  simp_rw [Finset.mul_sum]
  have hterm (i j : G) (y : P) :
      w y * ((star (d i) * d j) * C t y i j) =
        (star (d i) * d j) * (w y * C t y i j) := by ring
  simp_rw [hterm]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    · exact fun j _ => (hint i j).const_mul _
  · exact fun i _ => integrable_finsetSum _ (fun j _ => (hint i j).const_mul _)

private theorem spectralPolarization_yukawaFiberLaplace {G : Type*} [Fintype G]
    {C : ℝ → P → G → G → ℂ} {B m A : ℝ} (hm : 0 < m) (hA : 0 ≤ A)
    (hbound : ∀ t y i j, ‖C t y i j‖ ≤ B)
    (hcont : ∀ i j, Continuous (fun x : ℝ × P => C x.1 x.2 i j))
    (d : G → ℂ) (μ : FiniteMeasure (ℝ × P)) (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1)
    (hA5 : ∀ t : ℝ, 0 ≤ t → ∀ y,
      spectralFourierLaplace μ.toMeasure t y = spectralPolarization d (C (A + t) y))
    {t : ℝ} (ht : 0 ≤ t) (p : P) :
    spectralPolarization d (fun i j => packetYukawaTimeSlices C m p (A + t) i j) =
      spectralBranchLaplace (physicalYukawaFiber μ hm hA p) t := by
  rw [show spectralPolarization d (fun i j => packetYukawaTimeSlices C m p (A + t) i j) =
      yukawaCorrelationFourier (fun s y => spectralPolarization d (C s y)) m (A + t) p from
    (yukawaFourier_polarization C hm hbound hcont d (A + t) p).symm]
  have hF : yukawaCorrelationFourier (fun s y => spectralPolarization d (C s y)) m (A + t) p =
      yukawaCorrelationFourier (fun s y => spectralFourierLaplace μ.toMeasure (s - A) y)
        m (A + t) p := by
    unfold yukawaCorrelationFourier
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only [add_sub_cancel_left, hA5 t ht y])
  rw [hF, yukawaCorrelationFourier_spectralFourierLaplace hμ hm hA ht p,
    spectralBranchLaplace_eq_real]
  change (((2 * Real.pi) ^ 2 *
    (∫ E, Real.exp (-t * E) ∂yukawaShellFiber μ.toMeasure m A p) : ℝ) : ℂ) =
    (((∫ E, Real.exp (-t * E) ∂(shellFourierNormalization •
      yukawaShellFiber μ.toMeasure m A p)) : ℝ) : ℂ)
  rw [integral_smul_nnreal_measure]
  rfl

/-- A wedge continuation of the regularized real Fourier trace gives the
spectral gap for the unscaled fiber of the positive joint measure. -/
theorem support_yukawaShellFiber_of_polarization_wedge {G : Type} [Fintype G]
    {C : ℝ → P → G → G → ℂ} {σ : G → G} (hσ : Function.Involutive σ)
    {B m A b : ℝ} (hm : 0 < m) (hA : 0 ≤ A) (hb : 0 < b)
    (hbound : ∀ t y i j, ‖C t y i j‖ ≤ B)
    (hcont : ∀ i j, Continuous (fun x : ℝ × P => C x.1 x.2 i j))
    (hreflect : ∀ t y i j, C (-t) y i j = C t y (σ i) (σ j))
    (d : G → ℂ) {μ μ' : FiniteMeasure (ℝ × P)}
    (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) (hμ' : ∀ᵐ q ∂μ'.toMeasure, 0 ≤ q.1)
    (hA5 : ∀ t : ℝ, 0 ≤ t → ∀ y,
      spectralFourierLaplace μ.toMeasure t y =
        spectralPolarization d (fun i j => C (A + t) y (σ i) j))
    (hA5' : ∀ t : ℝ, 0 ≤ t → ∀ y,
      spectralFourierLaplace μ'.toMeasure t y =
        spectralPolarization (d ∘ σ) (fun i j => C (A + t) y (σ i) j))
    (p : P) {F : (ℂ × ℂ) → G → G → ℂ}
    (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) spectralFrequencyWedge)
    (htrace : ∀ q : ℝ, |q| < b → q ≠ 0 → ∀ i j,
      F (spectralDiagonalPair b (q : ℂ)) i j =
        spectralBranchFourier (packetYukawaTimeSlices C m p) q i j) :
    (yukawaShellFiber μ.toMeasure m A p).support ⊆ Ici b := by
  apply support_yukawaShellFiber_of_physicalYukawaFiber μ hm hA p
  exact support_Ici_of_positive_polarization_wedge hA hm hb hσ
    (fun t => packetYukawaTimeSlices_reflection hreflect m p t)
    (fun i j => integrable_packetYukawaTimeSlices hm hbound hcont p i j)
    hF htrace d (ae_physicalYukawaFiber_energy_ge μ hμ hm hA p)
    (ae_physicalYukawaFiber_energy_ge μ' hμ' hm hA p)
    (fun t ht => spectralPolarization_yukawaFiberLaplace hm hA
      (fun s y i j => hbound s y (σ i) j) (fun i j => hcont (σ i) j) d μ hμ hA5 ht p)
    (fun t ht => spectralPolarization_yukawaFiberLaplace hm hA
      (fun s y i j => hbound s y (σ i) j) (fun i j => hcont (σ i) j) (d ∘ σ) μ' hμ' hA5' ht p)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
