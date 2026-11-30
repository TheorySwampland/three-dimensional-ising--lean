module

public import NonzeroQFT.SpectralPacketEnergyUnique
public import NonzeroQFT.SpectralSupport

/-! Forward time delays preserve the support of a joint packet measure. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory Set
open scoped ENNReal

private def packetEnergyTimeDensity (A : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(A * q.1)))

private theorem measurable_packetEnergyTimeDensity (A : ℝ) :
    Measurable (packetEnergyTimeDensity A) := by
  unfold packetEnergyTimeDensity
  fun_prop

/-- Multiplication by `exp (-A * E)` defines a finite measure for a nonnegative delay
and almost everywhere nonnegative energy. -/
@[no_expose] def packetEnergyTimeWeight (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)))
    (A : ℝ) (hA : 0 ≤ A) (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) :
    FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨μ.toMeasure.withDensity (packetEnergyTimeDensity A), isFiniteMeasure_of_le μ.toMeasure ?_⟩
  calc
    _ ≤ μ.toMeasure.withDensity 1 := by
      apply withDensity_mono
      filter_upwards [hμ] with q hq
      change ENNReal.ofReal (Real.exp (-(A * q.1))) ≤ 1
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hA hq)))
    _ = μ.toMeasure := withDensity_one

/-- The forward time weight is everywhere strictly positive, so it preserves support. -/
theorem support_packetEnergyTimeWeight (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)))
    (A : ℝ) (hA : 0 ≤ A) (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) :
    (packetEnergyTimeWeight μ A hA hμ).toMeasure.support = μ.toMeasure.support :=
  NonzeroQFT.support_withDensity_of_ae_ne_zero _ (measurable_packetEnergyTimeDensity A)
    (ae_of_all _ fun _ => ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))

/-- The Fourier–Laplace transform of a time-weighted measure is the delayed transform. -/
theorem packetEnergyFourier_timeWeight (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)))
    (A : ℝ) (hA : 0 ≤ A) (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    packetEnergyFourier (packetEnergyTimeWeight μ A hA hμ) t y = packetEnergyFourier μ (t + A) y := by
  change (∫ q, packetEnergyFourierKernel t y q ∂(μ.toMeasure.withDensity (packetEnergyTimeDensity A))) =
    ∫ q, packetEnergyFourierKernel (t + A) y q ∂μ.toMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_packetEnergyTimeDensity A)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  simp only [packetEnergyTimeDensity, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    Complex.real_smul, Complex.ofReal_exp, packetEnergyFourierKernel, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- If a second positive measure represents the delayed transform, its support is the
support of the original energy and momentum measure. -/
theorem support_eq_of_packetEnergyFourier_delay
    {μ ν : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2))} {A : ℝ} (hA : 0 ≤ A)
    (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) (hν : ∀ᵐ q ∂ν.toMeasure, 0 ≤ q.1)
    (h : ∀ t, 0 ≤ t → ∀ y, packetEnergyFourier μ (t + A) y = packetEnergyFourier ν t y) :
    μ.toMeasure.support = ν.toMeasure.support := by
  have hw : ∀ᵐ q ∂(packetEnergyTimeWeight μ A hA hμ).toMeasure, 0 ≤ q.1 :=
    (withDensity_absolutelyContinuous _ _).ae_le hμ
  have heq : packetEnergyTimeWeight μ A hA hμ = ν := by
    apply packetEnergyFourier_injective _ _ hw hν
    intro t ht y
    rw [packetEnergyFourier_timeWeight, h t ht y]
  rw [← support_packetEnergyTimeWeight μ A hA hμ, heq]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
