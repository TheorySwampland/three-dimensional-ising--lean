module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Joint grid measures and their transverse marginals. -/

@[expose] public section
noncomputable section

namespace NonzeroQFT

open MeasureTheory
open scoped InnerProductSpace unitInterval

/-- Put each finite transverse measure on its own Bernstein grid slice. -/
def spectralPacketGridMeasure {P : Type*} [MeasurableSpace P] {N : ℕ}
    (ξ : Fin (N + 1) → FiniteMeasure P) : FiniteMeasure (I × P) :=
  ∑ j, (ξ j).map (fun p => (bernstein.z j, p))

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [MeasurableSpace P]
  [BorelSpace P] {N : ℕ}

/-- Integrating a time test against a Fourier character gives the corresponding
finite sum of time values times the individual transverse characteristic functions. -/
theorem integral_spectralPacketGridMeasure (ξ : Fin (N + 1) → FiniteMeasure P)
    (φ : I → ℂ) (hφ : Measurable φ) (y : P) :
    (∫ z, φ z.1 * Complex.exp ((⟪z.2, y⟫_ℝ : ℂ) * Complex.I)
        ∂((spectralPacketGridMeasure ξ).toMeasure)) =
      ∑ j, φ (bernstein.z j) * charFun (ξ j).toMeasure y := by
  let phase (p : P) := Complex.exp ((⟪p, y⟫_ℝ : ℂ) * Complex.I)
  let f (z : I × P) := φ z.1 * phase z.2
  let lift (j : Fin (N + 1)) (p : P) : I × P := (bernstein.z j, p)
  have hphase : Measurable phase := by dsimp [phase]; fun_prop
  have hf : Measurable f := (hφ.comp measurable_fst).mul (hphase.comp measurable_snd)
  have hlift (j : Fin (N + 1)) : Measurable (lift j) := measurable_const.prodMk measurable_id
  change (∫ z, f z ∂((∑ j, (ξ j).map (lift j) : FiniteMeasure (I × P)).toMeasure)) = _
  rw [FiniteMeasure.toMeasure_sum, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [FiniteMeasure.toMeasure_map, integral_map (hlift j).aemeasurable
      hf.aestronglyMeasurable]
    change (∫ p, φ (bernstein.z j) * phase p ∂((ξ j).toMeasure)) = _
    rw [integral_const_mul, charFun_apply]
  · intro j _
    rw [FiniteMeasure.toMeasure_map,
      integrable_map_measure hf.aestronglyMeasurable (hlift j).aemeasurable]
    change Integrable (fun p => φ (bernstein.z j) * phase p) (ξ j).toMeasure
    refine (integrable_const ‖φ (bernstein.z j)‖).mono'
      ((hphase.const_mul _).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    simp [phase, Complex.norm_exp_ofReal_mul_I]

/-- The time coordinate can be discarded by summing the Fourier characters of the slices. -/
theorem charFun_spectralPacketGridMeasure_map_snd (ξ : Fin (N + 1) → FiniteMeasure P) (y : P) :
    charFun ((spectralPacketGridMeasure ξ).map Prod.snd).toMeasure y =
      ∑ j, charFun (ξ j).toMeasure y := by
  rw [FiniteMeasure.toMeasure_map, charFun_apply, integral_map measurable_snd.aemeasurable
    (by fun_prop)]
  simpa only [one_mul] using
    integral_spectralPacketGridMeasure ξ (fun _ => 1) measurable_const y

/-- If the sum of the slice characteristic functions is fixed, the transverse
marginal of the entire grid measure equals that fixed finite measure. -/
theorem spectralPacketGridMeasure_map_snd_eq [CompleteSpace P] [SecondCountableTopology P]
    (ξ : Fin (N + 1) → FiniteMeasure P) (η : FiniteMeasure P)
    (h : ∀ y, (∑ j, charFun (ξ j).toMeasure y) = charFun η.toMeasure y) :
    (spectralPacketGridMeasure ξ).map Prod.snd = η := by
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext y
  exact (charFun_spectralPacketGridMeasure_map_snd ξ y).trans (h y)

end NonzeroQFT
end
