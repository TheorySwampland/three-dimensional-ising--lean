module

public import NonzeroQFT.TranslationHilbert
public import NonzeroQFT.TranslationEnergyCone
public import NonzeroQFT.TranslationMultiplierBound
public import NonzeroQFT.TranslationSymbol
public import NonzeroQFT.TranslationCalculus

/-! The contractive real translation symbol calculus on the actual polynomial OS Hilbert space. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory Set NonzeroQFT
open scoped InnerProductSpace NNReal

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (j : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror j)
local notation "vpos" => coordinate_packetNormal j
local notation "χ" => coordinatePacketTransverse j
local notation "χfix" => coordinatePacketTransverse_reflect j
local notation "hctr" => norm_polynomial_translation_le ν p ha hw hm (coordinateFieldMirror j) vpos χ χfix D

/-- Real translations of the actual tangent on the completion of its polynomial space. -/
def tangentRealTranslation (g : RealTranslation) : Hilbert D →L[ℂ] Hilbert D :=
  translationHilbert D vpos χ χfix hctr g.1 g.2

@[simp] theorem tangentRealTranslation_zero :
    tangentRealTranslation ν p ha hw hm j 0 = ContinuousLinearMap.id ℂ (Hilbert D) :=
  translationHilbert_zero D vpos χ χfix hctr

theorem tangentRealTranslation_add (g h : RealTranslation) :
    tangentRealTranslation ν p ha hw hm j (g + h) =
      tangentRealTranslation ν p ha hw hm j g * tangentRealTranslation ν p ha hw hm j h :=
  translationHilbert_add D vpos χ χfix hctr g.1 g.2 h.1 h.2

@[simp] theorem tangentRealTranslation_polynomial (g : RealTranslation)
    (P : Word (coordinateFieldMirror j) →₀ ℂ) :
    tangentRealTranslation ν p ha hw hm j g (polynomial D P : Hilbert D) =
      (polynomial D (action (translationWord vpos χ χfix g.1 g.2) P) : Hilbert D) :=
  translationHilbert_polynomial D vpos χ χfix hctr g.1 g.2 P

/-- Any cone-supported law for the real translation coefficient represents the Gram
products of the corresponding polynomial translates. -/
theorem tangentRealTranslation_gram_of_energy_measure
    (P : Word (coordinateFieldMirror j) →₀ ℂ)
    (ρ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hcone : ρ.toMeasure.support ⊆ coordinateSpectralCone)
    (hρ : ∀ (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin 2)),
      gram (kernel μ (coordinateFieldMirror j)) P
        (action (translationWord vpos χ χfix t y) P) = packetEnergyFourier ρ t y)
    (g h : RealTranslation) :
    ⟪tangentRealTranslation ν p ha hw hm j g (polynomial D P : Hilbert D),
      tangentRealTranslation ν p ha hw hm j h (polynomial D P : Hilbert D)⟫_ℂ =
    ∫ q : coordinateSpectralCone, star (realTranslationSymbol g q) * realTranslationSymbol h q
      ∂(ρ.toMeasure.comap Subtype.val) := by
  have hs : ∀ᵐ q ∂ρ.toMeasure, q ∈ coordinateSpectralCone :=
    Filter.mem_of_superset ρ.toMeasure.support_mem_ae hcone
  rw [tangentRealTranslation, tangentRealTranslation,
    inner_translationHilbert_polynomial_pair, inner_translationHilbert_polynomial, hρ]
  simp_rw [realTranslationSymbol_gram]
  change (∫ q, packetEnergyFourierKernel _ _ q ∂ρ.toMeasure) =
    ∫ q : coordinateSpectralCone, packetEnergyFourierKernel _ _ q.val ∂(ρ.toMeasure.comap Subtype.val)
  rw [integral_subtype_comap isClosed_coordinateSpectralCone.measurableSet,
    Measure.restrict_eq_self_of_ae_mem hs]
  rfl

/-- The spectral law of each polynomial, supported on the cone, controls all Gram
products of its real translates in the same Hilbert space. -/
theorem exists_tangentRealTranslation_gram_measure (P : Word (coordinateFieldMirror j) →₀ ℂ) :
    ∃ σ : FiniteMeasure coordinateSpectralCone,
      σ.toMeasure.real univ = ‖(polynomial D P : Hilbert D)‖ ^ 2 ∧
      ∀ g h : RealTranslation,
        ⟪tangentRealTranslation ν p ha hw hm j g (polynomial D P : Hilbert D),
          tangentRealTranslation ν p ha hw hm j h (polynomial D P : Hilbert D)⟫_ℂ =
        ∫ q, star (realTranslationSymbol g q) * realTranslationSymbol h q ∂σ.toMeasure := by
  obtain ⟨ρ, hcone, hρ⟩ := exists_coordinate_polynomial_translation_energy_measure_cone ν p ha hw hm j P
  let σ : FiniteMeasure coordinateSpectralCone :=
    ⟨ρ.toMeasure.comap Subtype.val, by infer_instance⟩
  have hpair (g h : RealTranslation) :
      ⟪tangentRealTranslation ν p ha hw hm j g (polynomial D P : Hilbert D),
        tangentRealTranslation ν p ha hw hm j h (polynomial D P : Hilbert D)⟫_ℂ =
        ∫ q, star (realTranslationSymbol g q) * realTranslationSymbol h q ∂σ.toMeasure :=
    tangentRealTranslation_gram_of_energy_measure ν p ha hw hm j P ρ hcone hρ g h
  refine ⟨σ, ?_, hpair⟩
  have hzero := hpair 0 0
  simp only [tangentRealTranslation_zero, ContinuousLinearMap.id_apply, realTranslationSymbol_zero] at hzero
  have he := congrArg Complex.re hzero
  simpa [inner_self_eq_norm_sq, measureReal_def, ← Complex.ofReal_pow] using he.symm

/-- Finite real translations satisfy the cone uniform norm bound on the full OS Hilbert space. -/
theorem tangentRealTranslation_combination_bound (c : RealTranslation →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (tangentRealTranslation ν p ha hw hm j) c‖ ≤
      ‖Finsupp.linearCombination ℂ realTranslationSymbol c‖ := by
  simpa only [Finsupp.linearCombination_apply] using
    translationMultiplier_norm_le _ (denseRange_polynomial D)
      (tangentRealTranslation ν p ha hw hm j) realTranslationSymbol
      (exists_tangentRealTranslation_gram_measure ν p ha hw hm j) c

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
