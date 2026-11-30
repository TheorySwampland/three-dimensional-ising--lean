module

public import NonzeroQFT.TranslationOperator
public import NonzeroQFT.TranslationContinuity
public import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Topology.Algebra.Star

/-! Adjoints of complex translations in the open coordinate tube. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.TranslationCalculus

variable {G V B : Type*}

private def starCoefficients (σ : G → G) (c : G →₀ ℂ) : G →₀ ℂ :=
  (c.mapRange star (star_zero ℂ)).mapDomain σ

private theorem linearCombination_starCoefficients {A : Type*}
    [AddCommMonoid A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
    (s : G → A) (σ : G → G) (hs : ∀ g, star (s g) = s (σ g)) (c : G →₀ ℂ) :
    Finsupp.linearCombination ℂ s (starCoefficients σ c) =
      star (Finsupp.linearCombination ℂ s c) := by
  rw [starCoefficients, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (fun i => zero_smul ℂ (s (σ i)))]
  simp only [Finsupp.linearCombination_apply, star_finsuppSum, Pi.star_apply, star_smul, hs,
    Function.comp_apply]

variable [NormedAddCommGroup V] [NormedSpace ℂ V]
  [StarAddMonoid V] [StarModule ℂ V] [ContinuousStar V]

theorem star_mem_symbolSpace (s : G → V) (σ : G → G) (hs : ∀ g, star (s g) = s (σ g))
    (x : SymbolSpace s) : star (x : V) ∈ SymbolSpace s := by
  refine (denseRange_linearCombination s).induction_on x ?_ ?_
  · exact (Submodule.isClosed_topologicalClosure _).preimage continuous_subtypeVal.star
  · intro c
    rw [coe_linearCombination, ← linearCombination_starCoefficients s σ hs]
    exact coe_linearCombination s (starCoefficients σ c) ▸
      (Finsupp.linearCombination ℂ (symbol s) (starCoefficients σ c)).property

/-- The adjoint of an element of the closed symbol span. -/
def symbolStar (s : G → V) (σ : G → G) (hs : ∀ g, star (s g) = s (σ g))
    (x : SymbolSpace s) : SymbolSpace s :=
  ⟨star (x : V), star_mem_symbolSpace s σ hs x⟩

@[simp] theorem coe_symbolStar (s : G → V) (σ : G → G) (hs : ∀ g, star (s g) = s (σ g))
    (x : SymbolSpace s) : (symbolStar s σ hs x : V) = star (x : V) := rfl

variable [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  [StarAddMonoid B] [StarModule ℂ B] [ContinuousStar B]

/-- The continuous calculus preserves adjoints on the closed symbol span. -/
theorem extend_star (s : G → V) (T : G → B)
    (h : ∀ c : G →₀ ℂ, ‖Finsupp.linearCombination ℂ T c‖ ≤ ‖Finsupp.linearCombination ℂ s c‖)
    (σ : G → G) (hs : ∀ g, star (s g) = s (σ g)) (ht : ∀ g, star (T g) = T (σ g))
    (x : SymbolSpace s) : extend s T (symbolStar s σ hs x) = star (extend s T x) := by
  refine (denseRange_linearCombination s).induction_on x ?_ ?_
  · have hc : Continuous (symbolStar s σ hs) := continuous_subtypeVal.star.subtype_mk _
    exact isClosed_eq ((extend s T).continuous.comp hc) (extend s T).continuous.star
  · intro c
    have hc : symbolStar s σ hs (Finsupp.linearCombination ℂ (symbol s) c) =
        Finsupp.linearCombination ℂ (symbol s) (starCoefficients σ c) := by
      apply Subtype.ext
      simp only [coe_symbolStar, coe_linearCombination, linearCombination_starCoefficients s σ hs]
    rw [hc, extend_linearCombination s T h, extend_linearCombination s T h,
      linearCombination_starCoefficients T σ ht]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.TranslationCalculus

namespace NonzeroQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped BoundedContinuousFunction ComplexConjugate

/-- Complex conjugation with reversal of the two transverse displacements. -/
def translationAdjointPoint (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![conj (z 0), -conj (z 1), -conj (z 2)]

@[simp] theorem coordinateTubeMargin_translationAdjointPoint (z : Fin 3 → ℂ) :
    coordinateTubeMargin 0 (translationAdjointPoint z) = coordinateTubeMargin 0 z := by
  simp [coordinateTubeMargin_zero, translationAdjointPoint]

/-- On spectral multipliers, taking the adjoint is pointwise conjugation. -/
theorem star_spectralTubeMultiplier {z : Fin 3 → ℂ} (hz : 0 ≤ coordinateTubeMargin 0 z) :
    star (spectralTubeMultiplier z) = spectralTubeMultiplier (translationAdjointPoint z) := by
  ext q
  rw [BoundedContinuousFunction.star_apply, spectralTubeMultiplier_apply hz,
    spectralTubeMultiplier_apply (by simpa using hz), Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [spectralTubeExponent, spectralGenerator, translationAdjointPoint, Fin.sum_univ_three]

/-- Reverse a real translation's transverse component. -/
def realTranslationAdjoint (g : RealTranslation) : RealTranslation := (g.1, -g.2)

@[simp] theorem translationAdjointPoint_realTranslationPoint (g : RealTranslation) :
    translationAdjointPoint (realTranslationPoint g) = realTranslationPoint (realTranslationAdjoint g) := by
  ext i
  fin_cases i <;> simp [translationAdjointPoint, realTranslationPoint, realTranslationAdjoint]

@[simp] theorem star_realTranslationSymbol (g : RealTranslation) :
    star (realTranslationSymbol g) = realTranslationSymbol (realTranslationAdjoint g) := by
  change star (spectralTubeMultiplier (realTranslationPoint g)) =
    spectralTubeMultiplier (realTranslationPoint (realTranslationAdjoint g))
  rw [star_spectralTubeMultiplier (by rw [realTranslationPoint_margin]; exact g.1.property),
    translationAdjointPoint_realTranslationPoint]

/-- The star of the interior multiplier in the closed symbol space is its adjoint multiplier. -/
theorem translationSymbolValue_adjoint {z : Fin 3 → ℂ} (hz : 0 < coordinateTubeMargin 0 z) :
    translationSymbolValue (translationAdjointPoint z) =
      TranslationCalculus.symbolStar realTranslationSymbol realTranslationAdjoint
        star_realTranslationSymbol (translationSymbolValue z) := by
  have hz' : 0 < coordinateTubeMargin 0 (translationAdjointPoint z) := by simpa using hz
  apply Subtype.ext
  rw [translationSymbolValue_coe (spectralTubeMultiplier_mem_closedSpan hz'),
    TranslationCalculus.coe_symbolStar, translationSymbolValue_coe (spectralTubeMultiplier_mem_closedSpan hz),
    star_spectralTubeMultiplier hz.le]

end NonzeroQFT

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (j : Fin 3)

/-- The adjoint of the original real translation reverses the transverse displacement. -/
theorem star_tangentRealTranslation (g : RealTranslation) :
    star (tangentRealTranslation ν p ha hw hm j g) =
      tangentRealTranslation ν p ha hw hm j (realTranslationAdjoint g) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact adjoint_translationHilbert _ _ _ _ _ g.1 g.2

/-- The Hilbert adjoint of an interior complex translation is the translation at the
conjugated time and reversed conjugated transverse displacement. -/
theorem adjoint_tangentTranslationOperator {z : Fin 3 → ℂ} (hz : 0 < coordinateTubeMargin 0 z) :
    (tangentTranslationOperator ν p ha hw hm j z).adjoint =
      tangentTranslationOperator ν p ha hw hm j (translationAdjointPoint z) := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  unfold tangentTranslationOperator
  rw [translationSymbolValue_adjoint hz]
  symm
  let T := tangentRealTranslation ν p ha hw hm j
  let D := datum_of_tangent ν p ha hw hm (coordinateFieldMirror j)
  let : ContinuousStar (Hilbert D →L[ℂ] Hilbert D) := ⟨ContinuousLinearMap.adjoint.continuous⟩
  refine TranslationCalculus.extend_star (B := Hilbert D →L[ℂ] Hilbert D)
    realTranslationSymbol T ?_ realTranslationAdjoint star_realTranslationSymbol ?_ _
  · exact tangentRealTranslation_combination_bound ν p ha hw hm j
  · exact star_tangentRealTranslation ν p ha hw hm j

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
