module

public import NonzeroQFT.AngularLinkOperator
public import NonzeroQFT.InsertionRealFrame

/-!
# Real action of the angular link operators

At a real angle the complex link operators act by the actual delayed
physical translations. The adjoint of the first link negates the reflected
displacement. These actions give the linked endpoint point words.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom NonzeroQFT

theorem AngularOrderedSplit.realLink_adjoint_time_nonneg {k : ℕ} (S : AngularOrderedSplit k)
    (i j : Fin 3) (α t : ℝ) (l : Fin 3) (h : angularLinkDelay t l ≤ S.linkAt i j α l i) :
    0 ≤ (-(coordinateFieldMirror i).reflect (S.realLink i j α t l)) i := by
  simpa [coordinateFieldMirror_reflect_apply] using S.realLink_time_nonneg i j α t l h

namespace InsertionOS

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i j : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)

/-- On the real axis the angular operator is the original strongly continuous
translation of the polynomial OS Hilbert space. -/
theorem angularOrderedLinkOperator_ofReal {k : ℕ} (S : AngularOrderedSplit k) (hij : i ≠ j)
    (α t : ℝ) (l : Fin 3) (hgap : angularLinkDelay t l ≤ S.linkAt i j α l i) :
    angularOrderedLinkOperator ν p ha hw hm i j S t l α =
      tangentRealTranslation ν p ha hw hm i
        (physicalRealTranslation i (S.realLink i j α t l) (S.realLink_time_nonneg i j α t l hgap)) := by
  rw [angularOrderedLinkOperator, angularLinkPoint_ofReal hij]
  change tangentTranslationOperator ν p ha hw hm i
    (twoPointTubeCoordinates i (fun r => (S.realLink i j α t l r : ℂ))) = _
  rw [← realTranslationPoint_physicalRealTranslation i (S.realLink i j α t l)
    (S.realLink_time_nonneg i j α t l hgap), tangentTranslationOperator_real]

/-- The real adjoint acts by the negative reflection of the delayed physical link. -/
theorem angularOrderedLinkOperator_adjoint_ofReal {k : ℕ}
    (S : AngularOrderedSplit k) (hij : i ≠ j) (α t : ℝ) (l : Fin 3)
    (hgap : angularLinkDelay t l ≤ S.linkAt i j α l i) :
    (angularOrderedLinkOperator ν p ha hw hm i j S t l α).adjoint =
      tangentRealTranslation ν p ha hw hm i
        (physicalRealTranslation i (-(coordinateFieldMirror i).reflect (S.realLink i j α t l))
          (S.realLink_adjoint_time_nonneg i j α t l hgap)) := by
  rw [angularOrderedLinkOperator_ofReal ν p ha hw hm i j S hij α t l hgap,
    ← ContinuousLinearMap.star_eq_adjoint, star_tangentRealTranslation,
    realTranslationAdjoint_physicalRealTranslation]

/-- The delayed real link translates every center of a point word. -/
theorem isPointWord_angularOrderedLinkOperator {k n : ℕ}
    (S : AngularOrderedSplit k) (hij : i ≠ j) (α t : ℝ) (l : Fin 3)
    (hgap : angularLinkDelay t l ≤ S.linkAt i j α l i)
    {x : Config 2 n} {X : Hilbert D} (hx : ∀ b, 0 < x b i) (hX : IsPointWord D x X) :
    IsPointWord D (fun b => x b + S.realLink i j α t l)
      (angularOrderedLinkOperator ν p ha hw hm i j S t l α X) := by
  rw [angularOrderedLinkOperator, angularLinkPoint_ofReal hij]
  exact isPointWord_tangentTranslationOperator_physical ν p ha hw hm i
    (S.realLink i j α t l) (S.realLink_time_nonneg i j α t l hgap) hx hX

/-- The real adjoint translates every center by the negative reflection of the link. -/
theorem isPointWord_adjoint_angularOrderedLinkOperator {k n : ℕ}
    (S : AngularOrderedSplit k) (hij : i ≠ j) (α t : ℝ) (l : Fin 3)
    (hgap : angularLinkDelay t l ≤ S.linkAt i j α l i)
    {x : Config 2 n} {X : Hilbert D} (hx : ∀ b, 0 < x b i) (hX : IsPointWord D x X) :
    IsPointWord D (fun b => x b - (coordinateFieldMirror i).reflect (S.realLink i j α t l))
      ((angularOrderedLinkOperator ν p ha hw hm i j S t l α).adjoint X) := by
  rw [angularOrderedLinkOperator, angularLinkPoint_ofReal hij]
  exact isPointWord_adjoint_tangentTranslationOperator_physical ν p ha hw hm i
    (S.realLink i j α t l) (S.realLink_time_nonneg i j α t l hgap) hx hX

/-- Absorb the adjoint first link into the left endpoint on the real bottom edge. -/
theorem isPointWord_angularOrderedLinkOperator_fold_left {k : ℕ}
    (S : AngularOrderedSplit k) (hij : i ≠ j) (α t : ℝ)
    (hgap : t / 2 ≤ S.linkAt i j α 0 i) {X : Hilbert D}
    (hx : ∀ b, 0 < S.leftAt i j α b i) (hX : IsPointWord D (S.leftAt i j α) X) :
    IsPointWord D (S.linkedLeft i j α t)
      ((angularOrderedLinkOperator ν p ha hw hm i j S t 0 α).adjoint X) := by
  change IsPointWord D (fun b => S.leftAt i j α b +
    -(coordinateFieldMirror i).reflect (S.linkAt i j α 0 - (t / 2) • Pi.single i 1)) _
  simpa only [AngularOrderedSplit.realLink_zero, sub_eq_add_neg] using isPointWord_adjoint_angularOrderedLinkOperator ν p ha hw hm i j S hij α t 0 hgap hx hX

/-- Absorb the last link into the right endpoint on the real bottom edge. -/
theorem isPointWord_angularOrderedLinkOperator_fold_right {k : ℕ}
    (S : AngularOrderedSplit k) (hij : i ≠ j) (α t : ℝ)
    (hgap : t / 2 ≤ S.linkAt i j α 2 i) {X : Hilbert D}
    (hx : ∀ b, 0 < S.rightAt i j α b i) (hX : IsPointWord D (S.rightAt i j α) X) :
    IsPointWord D (S.linkedRight i j α t)
      (angularOrderedLinkOperator ν p ha hw hm i j S t 2 α X) := by
  change IsPointWord D (fun b => S.rightAt i j α b +
    (S.linkAt i j α 2 - (t / 2) • Pi.single i 1)) _
  simpa only [AngularOrderedSplit.realLink_two] using isPointWord_angularOrderedLinkOperator ν p ha hw hm i j S hij α t 2 hgap hx hX

end InsertionOS

end ConstructiveQFT.Model.Ising3D.ScalingLimit
