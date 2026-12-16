module

public import UniqueCFT.Observation.CellNoise
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Finite signal laws for a noise coupling. The same nonnegative,
normalized real weights can be used for a Gaussian mixture and for the
underlying product probability space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {S : Type*} [Fintype S] [MeasurableSpace S] {p : S → ℝ}

/-- The discrete measure of a real probability vector. -/
def finiteLaw (p : S → ℝ) : Measure S :=
  Measure.sum fun σ => ENNReal.ofReal (p σ) • Measure.dirac σ

theorem finiteLaw_probability (hp : ∀ σ, 0 ≤ p σ) (h1 : ∑ σ, p σ = 1) :
    IsProbabilityMeasure (finiteLaw p) := by
  constructor
  simp only [finiteLaw, Measure.sum_apply_of_countable, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => hp σ), h1, ENNReal.ofReal_one]

variable [MeasurableSingletonClass S]

theorem integral_finiteLaw (hp : ∀ σ, 0 ≤ p σ) (F : S → ℝ) :
    (∫ σ, F σ ∂finiteLaw p) = ∑ σ, p σ * F σ := by
  rw [finiteLaw, integral_sum_dirac (x := fun σ : S => σ) (c := fun σ => ENNReal.ofReal (p σ))
    (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

theorem integral_finiteLaw_prod {W : Type*} [MeasurableSpace W] {ν : Measure W} [SFinite ν]
    (hp : ∀ σ, 0 ≤ p σ) (h1 : ∑ σ, p σ = 1) {F : S × W → ℝ}
    (hf : Integrable F ((finiteLaw p).prod ν)) :
    (∫ x, F x ∂(finiteLaw p).prod ν) = ∑ σ, p σ * noiseMean ν F σ := by
  let := finiteLaw_probability hp h1
  rw [integral_prod _ hf, integral_finiteLaw hp]
  rfl

end UniqueCFT.Observation
end
