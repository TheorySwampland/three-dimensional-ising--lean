module

public import NonzeroQFT.TranslationOperator

/-! The unit vacuum vector fixed by translations on the positive-time OS Hilbert space. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom NonzeroQFT
open scoped InnerProductSpace NNReal BoundedContinuousFunction

/-- The empty polynomial word, the constant field observable one. -/
def vacuum {μ : FieldLaw} {m : FieldMirror} (D : Datum μ m) : Hilbert D := (word D [] : State D)

theorem norm_vacuum {μ : FieldLaw} {m : FieldMirror} (D : Datum μ m) : ‖vacuum D‖ = 1 := by
  have h : ⟪vacuum D, vacuum D⟫_ℂ = 1 := by
    rw [vacuum, UniformSpace.Completion.inner_coe, inner_word]
    simp [kernel, mixedMoment]
  have hz := congrArg Complex.re h
  rw [show (⟪vacuum D, vacuum D⟫_ℂ).re = ‖vacuum D‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at hz
  change ‖vacuum D‖ ^ 2 = 1 at hz
  nlinarith [norm_nonneg (vacuum D)]

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (j : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror j)
local notation "T" => tangentRealTranslation ν p ha hw hm j

theorem tangentRealTranslation_vacuum (g : RealTranslation) : T g (vacuum D) = vacuum D := by
  simp [vacuum, word, tangentRealTranslation_polynomial, action_single, translationWord]

def vacuumSpectralPoint : coordinateSpectralCone := ⟨0, by simp [coordinateSpectralCone]⟩

private theorem realTranslationSymbol_vacuumSpectralPoint (g : RealTranslation) :
    realTranslationSymbol g vacuumSpectralPoint = 1 := by
  simp [realTranslationSymbol_apply, vacuumSpectralPoint, packetEnergyFourierKernel]

private theorem extend_fixed {H :Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (ops : RealTranslation → H →L[ℂ] H)
    (h : ∀ c : RealTranslation →₀ ℂ, ‖Finsupp.linearCombination ℂ ops c‖ ≤
      ‖Finsupp.linearCombination ℂ realTranslationSymbol c‖)
    (Ω : H) (hΩ : ∀ g, ops g Ω = Ω) (f : translationSymbolSpan) :
    TranslationCalculus.extend realTranslationSymbol ops f Ω = f.val vacuumSpectralPoint • Ω := by
  let L : translationSymbolSpan →L[ℂ] H :=
    (ContinuousLinearMap.apply ℂ H Ω).comp (TranslationCalculus.extend realTranslationSymbol ops)
  let R : translationSymbolSpan →L[ℂ] H :=
    (ContinuousLinearMap.toSpanSingleton ℂ Ω).comp
      ((BoundedContinuousFunction.evalCLM ℂ vacuumSpectralPoint).comp translationSymbolSpan.subtypeL)
  have hgen (g : RealTranslation) : L (TranslationCalculus.symbol realTranslationSymbol g) =
      R (TranslationCalculus.symbol realTranslationSymbol g) := by
    change TranslationCalculus.extend realTranslationSymbol ops _ Ω = realTranslationSymbol g vacuumSpectralPoint • Ω
    rw [TranslationCalculus.extend_symbol realTranslationSymbol ops h, realTranslationSymbol_vacuumSpectralPoint,
      one_smul, hΩ]
  change L f = R f
  refine (TranslationCalculus.denseRange_linearCombination realTranslationSymbol).induction_on f
    (isClosed_eq L.continuous R.continuous) (fun c => ?_)
  change L.toLinearMap _ = R.toLinearMap _
  rw [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination]
  apply congrArg (fun u => Finsupp.linearCombination ℂ u c)
  exact funext hgen

/-- A bounded spectral symbol acts on the vacuum by its value at zero energy and momentum. -/
theorem translationCalculus_vacuum (f : translationSymbolSpan) :
    TranslationCalculus.extend realTranslationSymbol T f (vacuum D) = f.val vacuumSpectralPoint • vacuum D := by
  apply extend_fixed
  · exact tangentRealTranslation_combination_bound ν p ha hw hm j
  · exact tangentRealTranslation_vacuum ν p ha hw hm j

/-- Every interior complex translation fixes the same normalized field vacuum. -/
theorem tangentTranslationOperator_vacuum {z : Fin 3 → ℂ} (hz : 0 < coordinateTubeMargin 0 z) :
    tangentTranslationOperator ν p ha hw hm j z (vacuum D) = vacuum D := by
  rw [tangentTranslationOperator, translationCalculus_vacuum, translationSymbolValue_coe
    (spectralTubeMultiplier_mem_closedSpan hz), spectralTubeMultiplier_apply hz.le]
  simp [vacuumSpectralPoint, spectralTubeExponent, spectralGenerator, Fin.sum_univ_three]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
