module

public import NonzeroQFT.SpectralJumpKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrated Poisson lower bound

Integrating the positive jump over an interval controls the spectral mass of
each smaller interval with room for the jump width at both ends.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NonzeroQFT

private theorem inv_le_spectralJumpKernel {ε x E : ℝ} (hε : 0 < ε)
    (hx : x ∈ Icc (E - ε) (E + ε)) : ε⁻¹ ≤ spectralJumpKernel ε x E := by
  have hd : 0 < (E - x) ^ 2 + ε ^ 2 := by positivity
  have hsq : (E - x) ^ 2 ≤ ε ^ 2 := by
    have habs : |E - x| ≤ ε := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    calc
      (E - x) ^ 2 = |E - x| ^ 2 := (sq_abs _).symm
      _ ≤ ε ^ 2 := by gcongr
  rw [spectralJumpKernel, ← one_div ε, div_le_div_iff₀ hε hd]
  nlinarith

private theorem one_le_lintegral_spectralJumpKernel {ε A B E : ℝ}
    (hε : 0 < ε) (hA : A ≤ E - ε) (hB : E + ε ≤ B) :
    1 ≤ ∫⁻ x in Icc A B, ENNReal.ofReal (spectralJumpKernel ε x E) := by
  calc
    1 ≤ ∫⁻ _ in Icc (E - ε) (E + ε), ENNReal.ofReal ε⁻¹ := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
        show E + ε - (E - ε) = 2 * ε by ring]
      have he : ε⁻¹ * (2 * ε) = 2 := by field_simp
      rw [he]
      norm_num
    _ ≤ ∫⁻ x in Icc (E - ε) (E + ε), ENNReal.ofReal (spectralJumpKernel ε x E) := by
      apply setLIntegral_mono' measurableSet_Icc
      exact fun _ hx => ENNReal.ofReal_le_ofReal (inv_le_spectralJumpKernel hε hx)
    _ ≤ ∫⁻ x in Icc A B, ENNReal.ofReal (spectralJumpKernel ε x E) :=
      lintegral_mono_set (Icc_subset_Icc hA hB)

/-- The energy mass of an inner interval is bounded by the jump integral over
an outer interval, for every width that fits in the margins. -/
theorem measure_Icc_le_lintegral_spectralJumpKernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ε A B a b : ℝ} (hε : 0 < ε) (hA : A + ε ≤ a) (hB : b + ε ≤ B) :
    μ (Icc a b) ≤ ∫⁻ x in Icc A B, ∫⁻ E, ENNReal.ofReal (spectralJumpKernel ε x E) ∂μ
      ∂volume := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (spectralJumpKernel ε p.1 p.2)) := by
    unfold spectralJumpKernel
    fun_prop
  rw [lintegral_lintegral_swap (μ := volume.restrict (Icc A B)) (ν := μ)
    (f := fun x E => ENNReal.ofReal (spectralJumpKernel ε x E)) hm.aemeasurable]
  calc
    μ (Icc a b) = ∫⁻ _ in Icc a b, (1 : ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ E in Icc a b, ∫⁻ x in Icc A B, ENNReal.ofReal (spectralJumpKernel ε x E) ∂volume ∂μ := by
      apply setLIntegral_mono' measurableSet_Icc
      exact fun _ hx => one_le_lintegral_spectralJumpKernel hε
        (by linarith [hx.1]) (by linarith [hx.2])
    _ ≤ ∫⁻ E, ∫⁻ x in Icc A B, ENNReal.ofReal (spectralJumpKernel ε x E) ∂volume ∂μ :=
      lintegral_mono' Measure.restrict_le_self le_rfl

end NonzeroQFT
