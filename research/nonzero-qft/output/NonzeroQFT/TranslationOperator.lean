module

public import NonzeroQFT.TranslationCone
public import NonzeroQFT.TranslationWeakTube
public import NonzeroQFT.TranslationSymbolDerivative

/-! Complex translation on the actual positive-time polynomial OS Hilbert space. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The margin in a coordinate tube is superadditive. -/
theorem spectralTubeMargin_add_le (z w : Fin 3 → ℂ) :
    coordinateTubeMargin 0 z + coordinateTubeMargin 0 w ≤ coordinateTubeMargin 0 (z + w) := by
  simp only [coordinateTubeMargin_zero, Pi.add_apply, Complex.add_re, Complex.add_im]
  linarith [abs_add_le (z 1).im (w 1).im, abs_add_le (z 2).im (w 2).im]

/-- Interior complex translations compose by addition of their parameters. -/
theorem translationSymbolValue_add {z w : Fin 3 → ℂ} (hz : 0 < coordinateTubeMargin 0 z)
    (hw : 0 < coordinateTubeMargin 0 w) :
    translationSymbolValue (z + w) = TranslationCalculus.symbolMul realTranslationSymbol
      realTranslationSymbol_add (translationSymbolValue z) (translationSymbolValue w) := by
  have hzw := (add_pos hz hw).trans_le (spectralTubeMargin_add_le z w)
  apply Subtype.ext
  rw [translationSymbolValue_coe (spectralTubeMultiplier_mem_closedSpan hzw),
    TranslationCalculus.coe_symbolMul, translationSymbolValue_coe (spectralTubeMultiplier_mem_closedSpan hz),
    translationSymbolValue_coe (spectralTubeMultiplier_mem_closedSpan hw)]
  ext q
  simp only [FunLike.coe_mul, Pi.mul_apply, spectralTubeMultiplier_apply hz.le,
    spectralTubeMultiplier_apply hw.le, spectralTubeMultiplier_apply hzw.le, ← Complex.exp_add]
  congr 1
  simp [spectralTubeExponent, add_mul, Finset.sum_add_distrib]

section SymbolCalculus

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
variable (T : RealTranslation → B)
variable (h : ∀ c : RealTranslation →₀ ℂ, ‖Finsupp.linearCombination ℂ T c‖ ≤
  ‖Finsupp.linearCombination ℂ realTranslationSymbol c‖)

include h

theorem norm_extend_translationSymbolValue_le_one (z : Fin 3 → ℂ) :
    ‖TranslationCalculus.extend realTranslationSymbol T (translationSymbolValue z)‖ ≤ 1 := by
  have hnorm := TranslationCalculus.norm_extend_le_one realTranslationSymbol T h
  have hn := (TranslationCalculus.extend realTranslationSymbol T).le_opNorm (translationSymbolValue z)
  exact hn.trans ((mul_le_mul hnorm (norm_translationSymbolValue_le_one z) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _))

theorem extend_translationSymbolValue_real (g : RealTranslation) :
    TranslationCalculus.extend realTranslationSymbol T (translationSymbolValue (realTranslationPoint g)) =
      T g := by
  rw [translationSymbolValue_real]
  exact TranslationCalculus.extend_symbol realTranslationSymbol T h g

end SymbolCalculus

section AlgebraCalculus
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
variable (T : RealTranslation → B)
variable (h : ∀ c : RealTranslation →₀ ℂ, ‖Finsupp.linearCombination ℂ T c‖ ≤
  ‖Finsupp.linearCombination ℂ realTranslationSymbol c‖)
include h

theorem extend_translationSymbolValue_add (hT : ∀ g k, T (g + k) = T g * T k)
    {z w : Fin 3 → ℂ} (hz : 0 < coordinateTubeMargin 0 z) (hw : 0 < coordinateTubeMargin 0 w) :
    TranslationCalculus.extend realTranslationSymbol T (translationSymbolValue (z + w)) =
      TranslationCalculus.extend realTranslationSymbol T (translationSymbolValue z) *
        TranslationCalculus.extend realTranslationSymbol T (translationSymbolValue w) := by
  rw [translationSymbolValue_add hz hw]
  exact TranslationCalculus.extend_mul realTranslationSymbol T h realTranslationSymbol_add hT _ _

end AlgebraCalculus
end NonzeroQFT

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT OsterwalderSchraderAxiom
open scoped InnerProductSpace NNReal

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (j : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror j)
local notation "T" => tangentRealTranslation ν p ha hw hm j
local notation "Tbound" => tangentRealTranslation_combination_bound ν p ha hw hm j

/-- Joint translation of the actual field in the frame of coordinate time `j`.
The operator is the uniform extension of the real translation action on polynomials. -/
def tangentTranslationOperator (z : Fin 3 → ℂ) : Hilbert D →L[ℂ] Hilbert D :=
  TranslationCalculus.extend realTranslationSymbol T (translationSymbolValue z)

/-- Complex translations are contractions on the entire OS Hilbert space. -/
theorem norm_tangentTranslationOperator_le_one (z : Fin 3 → ℂ) :
    ‖tangentTranslationOperator ν p ha hw hm j z‖ ≤ 1 :=
by
  unfold tangentTranslationOperator
  apply norm_extend_translationSymbolValue_le_one
  exact tangentRealTranslation_combination_bound ν p ha hw hm j

/-- Formula (A17) is holomorphic in operator norm on the open coordinate tube. -/
theorem differentiableOn_tangentTranslationOperator :
    DifferentiableOn ℂ (tangentTranslationOperator ν p ha hw hm j)
      {z | 0 < coordinateTubeMargin 0 z} :=
  (TranslationCalculus.extend realTranslationSymbol T).differentiable.comp_differentiableOn
    (differentiableOn_translationSymbolValue_of_mem (fun _ h => spectralTubeMultiplier_mem_closedSpan h))

/-- At each real parameter the continuation agrees with translation of the original field. -/
theorem tangentTranslationOperator_real (g : RealTranslation) :
    tangentTranslationOperator ν p ha hw hm j (realTranslationPoint g) = T g :=
by
  unfold tangentTranslationOperator
  apply extend_translationSymbolValue_real
  exact tangentRealTranslation_combination_bound ν p ha hw hm j

/-- In particular, a real translation acts directly on every smearing in each original word. -/
theorem tangentTranslationOperator_polynomial (g : RealTranslation)
    (P : Word (coordinateFieldMirror j) →₀ ℂ) :
    tangentTranslationOperator ν p ha hw hm j (realTranslationPoint g) (polynomial D P : Hilbert D) =
      (polynomial D (action (translationWord (coordinate_packetNormal j) (coordinatePacketTransverse j)
        (coordinatePacketTransverse_reflect j) g.1 g.2) P) : Hilbert D) := by
  rw [tangentTranslationOperator_real, tangentRealTranslation_polynomial]

/-- The same Hilbert operators multiply across complex interior displacements. -/
theorem tangentTranslationOperator_add {z w : Fin 3 → ℂ} (hz : 0 < coordinateTubeMargin 0 z)
    (hw' : 0 < coordinateTubeMargin 0 w) :
    tangentTranslationOperator ν p ha hw hm j (z + w) =
      (tangentTranslationOperator ν p ha hw hm j z).comp (tangentTranslationOperator ν p ha hw hm j w) :=
by
  unfold tangentTranslationOperator
  change TranslationCalculus.extend realTranslationSymbol T (translationSymbolValue (z + w)) =
    TranslationCalculus.extend realTranslationSymbol T (translationSymbolValue z) *
      TranslationCalculus.extend realTranslationSymbol T (translationSymbolValue w)
  apply extend_translationSymbolValue_add T _ _ hz hw'
  · exact tangentRealTranslation_combination_bound ν p ha hw hm j
  · exact tangentRealTranslation_add ν p ha hw hm j

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
