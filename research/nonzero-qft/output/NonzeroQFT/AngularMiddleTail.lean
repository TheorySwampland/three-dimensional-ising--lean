module

public import NonzeroQFT.AngularLinkOperatorReal
public import NonzeroQFT.AngularPhysicalBoundsTail

/-! The uniform spectral error for both linked real endpoints of the angular product. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT OsterwalderSchraderAxiom

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i j : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)

/-- The same A36 cutoff estimate applies to both linked real endpoint vectors.
The insertion, threshold and modulus bound can be fixed before the real angle. -/
theorem norm_sub_dyadic_angularOrderedLinkOperator
    {M : MomentDistribution} {K : CorrelationKernel} {t : ℝ} {ht : 0 < t}
    {hM : RepresentsFieldMoments μ M} {hK : HasMeasurableSeparatedDensity M K}
    {hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}}
    {A : PointInsertion D hM hK hc ht} {B q : ℝ} {q₀ : ℕ → ℝ → ℝ}
    (hcut : A.HasCutoffBound B q₀) (hB : 0 < B) {k : ℕ}
    (S : AngularOrderedSplit k) (hij : i ≠ j) {γ α : ℝ} (hγ : 0 < γ) (htγ : t ≤ γ)
    (hmargin : (∀ l, γ ≤ S.linkAt i j α l i) ∧
      AngularClusterMargin i γ (S.leftAt i j α) ∧ AngularClusterMargin i γ (S.rightAt i j α) ∧
      ∀ s ≤ γ, AngularClusterMargin i γ (S.linkedLeft i j α s) ∧
        AngularClusterMargin i γ (S.linkedRight i j α s))
    (hq : q₀ k γ ≤ q) {v w : Hilbert D}
    (hv : IsPointWord D (S.leftAt i j α) v) (hw' : IsPointWord D (S.rightAt i j α) w)
    (n : ℕ) :
    let Q := angularOrderedLinkOperator ν p ha hw hm i j S t
    let R := angularCutoffRadius q (Real.log 2 / 2) B
    let T := insertionSpectralCutoff A.selfAdjoint
    let error := (2 * Real.sqrt B) * Real.exp (-(Real.log 2 / 2) * Real.exp (R n ^ 2 / (16 * B)))
    ‖(T (R (n + 1)) - T (R n)) ((Q 0 α).adjoint v)‖ ≤ error ∧
      ‖(T (R (n + 1)) - T (R n)) (Q 2 α w)‖ ≤ error := by
  obtain ⟨hlinks, hL, hR, hlinked⟩ := hmargin
  obtain ⟨hLinkedL, hLinkedR⟩ := hlinked t htγ
  have hgap₀ : t / 2 ≤ S.linkAt i j α 0 i := by linarith only [hγ, htγ, hlinks 0]
  have hgap₂ : t / 2 ≤ S.linkAt i j α 2 i := by linarith only [hγ, htγ, hlinks 2]
  have hleft := isPointWord_angularOrderedLinkOperator_fold_left ν p ha hw hm i j S hij α t
    hgap₀ (fun b => hγ.trans_le (hL.1 b)) hv
  have hright := isPointWord_angularOrderedLinkOperator_fold_right ν p ha hw hm i j S hij α t
    hgap₂ (fun b => hγ.trans_le (hR.1 b)) hw'
  exact ⟨hcut.norm_sub_dyadic hB hleft hγ hLinkedL.1 (fun _ _ hab => hLinkedL.le_dist hab) hq n,
    hcut.norm_sub_dyadic hB hright hγ hLinkedR.1 (fun _ _ hab => hLinkedR.le_dist hab) hq n⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
