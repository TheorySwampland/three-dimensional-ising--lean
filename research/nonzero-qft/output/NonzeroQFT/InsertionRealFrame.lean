module

public import NonzeroQFT.InsertionRealTranslation
public import NonzeroQFT.TranslationAdjoint
public import NonzeroQFT.TwoPointTubeGeometry
import NonzeroQFT.RegularityNativeMirror

/-! Real translations of point words in physical coordinates. -/

@[expose] public section

noncomputable section

namespace NonzeroQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit ConstructiveQFT.OsterwalderSchraderAxiom

/-- Split a physical displacement into nonnegative time and transverse displacement. -/
def physicalRealTranslation (i : Fin 3) (d : Point 2) (hd : 0 ≤ d i) : RealTranslation :=
  (⟨d i, hd⟩, WithLp.toLp 2 (fun k : Fin 2 => d (i.succAbove k)))

theorem realTranslationPoint_physicalRealTranslation (i : Fin 3) (d : Point 2) (hd : 0 ≤ d i) :
    realTranslationPoint (physicalRealTranslation i d hd) =
      twoPointTubeCoordinates i (fun k => (d k : ℂ)) := by
  funext k
  fin_cases k <;> rfl

/-- The normal and transverse components assemble into the original displacement. -/
theorem coordinatePacketTransverse_physicalRealTranslation (i : Fin 3) (d : Point 2)
    (hd : 0 ≤ d i) :
    ((physicalRealTranslation i d hd).1 : ℝ) • (Pi.single i 1 : Point 2) +
      coordinatePacketTransverse i (physicalRealTranslation i d hd).2 = d :=
  coordinatePacketTransverse_split i d

/-- Reversing the transverse displacement is negative reflection in the physical frame. -/
theorem realTranslationAdjoint_physicalRealTranslation (i : Fin 3) (d : Point 2)
    (hd : 0 ≤ d i) (hd' : 0 ≤ (-(coordinateFieldMirror i).reflect d) i) :
    realTranslationAdjoint (physicalRealTranslation i d hd) =
      physicalRealTranslation i (-(coordinateFieldMirror i).reflect d) hd' := by
  apply Prod.ext
  · apply Subtype.ext
    change d i = (-(coordinateFieldMirror i).reflect d) i
    simp [coordinateFieldMirror_reflect_apply]
  · ext k
    change -d (i.succAbove k) = (-(coordinateFieldMirror i).reflect d) (i.succAbove k)
    simp [coordinateFieldMirror_reflect_apply, Fin.succAbove_ne]

end NonzeroQFT

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT OsterwalderSchraderAxiom

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)

/-- A real translation shifts a point word by its physical displacement. -/
theorem isPointWord_tangentTranslationOperator_physical (d : Point 2) (hd : 0 ≤ d i)
    {k : ℕ} {x : Config 2 k} {X : Hilbert D}
    (hx : ∀ b, 0 < (coordinateFieldMirror i).level (x b)) (hX : IsPointWord D x X) :
    IsPointWord D (fun b => x b + d)
      (tangentTranslationOperator ν p ha hw hm i
        (twoPointTubeCoordinates i (fun j => (d j : ℂ))) X) := by
  simpa only [add_assoc, coordinatePacketTransverse_physicalRealTranslation,
    realTranslationPoint_physicalRealTranslation] using
    isPointWord_tangentTranslationOperator ν p ha hw hm i (physicalRealTranslation i d hd) hx hX

/-- The adjoint shifts a point word by the negative reflection of the physical displacement. -/
theorem isPointWord_adjoint_tangentTranslationOperator_physical (d : Point 2) (hd : 0 ≤ d i)
    {k : ℕ} {x : Config 2 k} {X : Hilbert D}
    (hx : ∀ b, 0 < (coordinateFieldMirror i).level (x b)) (hX : IsPointWord D x X) :
    IsPointWord D (fun b => x b - (coordinateFieldMirror i).reflect d)
      ((tangentTranslationOperator ν p ha hw hm i
        (twoPointTubeCoordinates i (fun j => (d j : ℂ)))).adjoint X) := by
  have hd' : 0 ≤ (-(coordinateFieldMirror i).reflect d) i := by
    simpa [coordinateFieldMirror_reflect_apply] using hd
  rw [← realTranslationPoint_physicalRealTranslation i d hd, tangentTranslationOperator_real,
    ← ContinuousLinearMap.star_eq_adjoint, star_tangentRealTranslation,
    realTranslationAdjoint_physicalRealTranslation i d hd hd', ← tangentTranslationOperator_real,
    realTranslationPoint_physicalRealTranslation]
  simpa only [sub_eq_add_neg] using
    isPointWord_tangentTranslationOperator_physical ν p ha hw hm i
      (-(coordinateFieldMirror i).reflect d) hd' hx hX

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
