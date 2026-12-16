module

public import UniqueCFT.Analysis.Signed.Complex
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# First moments of local vectors

The probability space may contain variables besides the two local
records. A vector belongs to a local space up to equality almost
everywhere in the ambient law.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]

theorem Reading.of_vector {u : Lp ℝ 2 P} (hu : u ∈ lpMeas ℝ ℝ m 2 P) : Reading P m u :=
  ⟨mem_lpMeas_iff_aestronglyMeasurable.mp hu, (Lp.memLp u).integrable (by norm_num)⟩

theorem ComplexReading.of_vector {u : Lp ℂ 2 P} (hu : u ∈ lpMeas ℂ ℂ m 2 P) :
    ComplexReading P m u :=
  ⟨mem_lpMeas_iff_aestronglyMeasurable.mp hu, (Lp.memLp u).integrable (by norm_num)⟩

private theorem integral_le_vector {E : Type*} [NormedAddCommGroup E] (u : Lp E 2 P) :
    (∫ x, ‖u x‖ ∂P) ≤ ‖u‖ := by
  have hi := (Lp.memLp u).integrable (by norm_num)
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg (u x)),
    ofReal_integral_norm_eq_lintegral_eNorm hi, ← eLpNorm_one_eq_lintegral_eNorm
      (Lp.aestronglyMeasurable u)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

theorem size_le_norm (u : Lp ℝ 2 P) : size P u ≤ ‖u‖ := by
  simpa only [size, Real.norm_eq_abs] using integral_le_vector u

theorem complexSize_le_norm (u : Lp ℂ 2 P) : complexSize P u ≤ ‖u‖ :=
  integral_le_vector u

theorem Reading.size_le {F : Ω → ℝ} (hf : Reading P m F) {A : ℝ}
    (hb : ∀ᵐ x ∂P, |F x| ≤ A) : size P F ≤ A := by
  simpa [size] using
    integral_mono_ae hf.integrable.abs (integrable_const A) hb

theorem ComplexReading.size_le {F : Ω → ℂ} (hf : ComplexReading P m F) {A : ℝ}
    (hb : ∀ᵐ x ∂P, ‖F x‖ ≤ A) : complexSize P F ≤ A := by
  simpa [complexSize] using
    integral_mono_ae hf.integrable.norm (integrable_const A) hb

end UniqueCFT.Signed

end
