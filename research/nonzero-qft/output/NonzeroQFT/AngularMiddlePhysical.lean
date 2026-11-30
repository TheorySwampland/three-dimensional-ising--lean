module

public import NonzeroQFT.AngularMiddleTrace
public import NonzeroQFT.AngularLinkOperatorReal

/-! Real trace of the angular cutoff built from the three physical translation operators. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom NonzeroQFT Filter Set
open scoped Topology

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i j : Fin 3)

local notation "OS" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)
local notation "Q" => angularOrderedLinkOperator ν p ha hw hm i j

/-- The actual three translations in (A43) recover the rotated full density as the two
cutoffs tend to infinity. Only the unshifted endpoint values of the lower-order vectors
are needed, at the opposite angle in the first inner-product slot. -/
theorem tendsto_angularOrderedLinkInsertion_real_fullMoment {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M)
    (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ))
    (hcont : ∀ n, ContinuousOn (separatedMollifiedDensity μ n) {x | Function.Injective x})
    {t : ℝ} (ht : 0 < t) (A : PointInsertion OS hM hK hcont ht)
    {k : ℕ} (D : AngularOrderedSplit k) (hij : i ≠ j) (α : ℝ)
    {γ : ℝ} (hγ : 0 < γ) (htγ : t ≤ γ) (hlink : ∀ l, γ ≤ D.linkAt i j α l i)
    (hL : AngularClusterMargin i γ (D.leftAt i j α))
    (hR : AngularClusterMargin i γ (D.rightAt i j α))
    (hlL : AngularClusterMargin i γ (D.linkedLeft i j α t))
    (hlR : AngularClusterMargin i γ (D.linkedRight i j α t))
    (hfull : Function.Injective ((D.rotate i j α).reconstruct i))
    (v w : ℂ → Hilbert OS) (hv : IsPointWord OS (D.leftAt i j α) (v (-α)))
    (hword : IsPointWord OS (D.rightAt i j α) (w α))
    {I : Type*} {l : Filter I} (R : I → ℝ) (hpos : ∀ b, 0 ≤ R b) (hlim : Tendsto R l atTop) :
    Tendsto (fun b => angularInsertion v w (Q D t 0) (Q D t 1) (Q D t 2)
      (insertionSpectralCutoff A.selfAdjoint (R b)) α) l
      (𝓝 (mollifiedDensity μ (2*k+2) ((D.rotate i j α).reconstruct i) : ℂ)) := by
  have hinj {y : Config 2 k} (h : AngularClusterMargin i γ y) : Function.Injective y :=
    fun _ _ he => (h.strictMono hγ).injective (congrFun he i)
  have hposL : ∀ b, 0 < (D.linkedLeft i j α t b) i := fun b => hγ.trans_le (hlL.1 b)
  have hposR : ∀ b, 0 < (D.linkedRight i j α t b) i := fun b => hγ.trans_le (hlR.1 b)
  have hsmall (l : Fin 3) := (angularLinkDelay_le ht.le l).trans (htγ.trans (hlink l))
  apply tendsto_angularInsertion_real_fullMoment
    (translationInvariantMoments_of_tangent ν p ha hw hm) hM hK hcont OS ht A D α
    hposL (hinj hlL) hposR (hinj hlR) hfull (htγ.trans (hlink 1)) v w
    (Q D t 0) (Q D t 1) (Q D t 2) _ _ _ R hpos hlim
  · exact isPointWord_angularOrderedLinkOperator_fold_left ν p ha hw hm i j D hij α t
      (hsmall 0) (fun b => hγ.trans_le (hL.1 b)) hv
  · exact isPointWord_angularOrderedLinkOperator_fold_right ν p ha hw hm i j D hij α t
      (hsmall 2) (fun b => hγ.trans_le (hR.1 b)) hword
  · intro X hX
    exact isPointWord_angularOrderedLinkOperator ν p ha hw hm i j D hij α t 1 (hsmall 1)
      (insertionPointCenters_pos i ht 1 hposR) hX

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
