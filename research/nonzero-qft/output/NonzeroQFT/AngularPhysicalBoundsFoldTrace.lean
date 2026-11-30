module

public import NonzeroQFT.AngularMiddlePhysical
public import NonzeroQFT.AngularPhysicalBoundsFold

/-! Real traces of the cutoff matrix elements for the endpoint cluster orbits. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT OsterwalderSchraderAxiom Filter
open scoped Topology

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i j : Fin 3)

local notation "OS" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)
local notation "Q" => angularOrderedLinkOperator ν p ha hw hm i j

/-- At each real angle in the common endpoint window, the physical two-insertion
cutoff converges to the full density of the original tuple rotated at that angle. -/
theorem tendsto_angularOrderedInsertion_real_sorted {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M)
    (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ))
    (hcont : ∀ n, ContinuousOn (separatedMollifiedDensity μ n) {x | Function.Injective x})
    {t : ℝ} (ht : 0 < t) (A : PointInsertion OS hM hK hcont ht)
    {k : ℕ} (x : Config 2 (2 * k + 2)) (hx : Function.Injective x) (hij : i ≠ j)
    {rL rR : ℝ}
    (L : AngularClusterOrbit OS i j hij (angularOrderedSplit i x).left rL)
    (R : AngularClusterOrbit OS i j hij (angularOrderedSplit i x).right rR)
    (α : ℝ) (hαL : |α| < rL) (hαR : |α| < rR)
    {γ : ℝ} (hγ : 0 < γ) (htγ : t ≤ γ)
    (hlinks : ∀ l, γ ≤ (angularOrderedSplit i x).linkAt i j α l i)
    (hL : AngularClusterMargin i γ ((angularOrderedSplit i x).leftAt i j α))
    (hR : AngularClusterMargin i γ ((angularOrderedSplit i x).rightAt i j α))
    {I : Type*} {l : Filter I} (ρ : I → ℝ) (hpos : ∀ b, 0 ≤ ρ b) (hlim : Tendsto ρ l atTop) :
    let S := angularOrderedSplit i x
    Tendsto (fun b => angularInsertion L.value R.value (Q S t 0) (Q S t 1) (Q S t 2)
      (insertionSpectralCutoff A.selfAdjoint (ρ b)) α) l
      (𝓝 (mollifiedDensity μ (2 * k + 2) (planeConfigRotation i j hij α x) : ℂ)) := by
  let S := angularOrderedSplit i x
  have hrotate : (S.rotate i j α).reconstruct i = planeConfigRotation i j hij α x :=
    angularOrderedSplit_reconstruct_rotate hij x α
  have hfull : Function.Injective ((S.rotate i j α).reconstruct i) := by
    rw [hrotate]
    exact (rotationPointEquiv _ (planeRotation_orthogonal hij α)).injective.comp hx
  have hfold := angularPhysicalFold_of_margin ν p ha hw hm i j S hij L R hγ ht.le htγ
    hαL hαR hlinks hL hR
  have hleft : IsPointWord OS (S.leftAt i j α) (L.value (-α)) := by
    simpa only [Complex.conj_ofReal] using L.left_realTrace S α hαL
  simpa only [hrotate] using tendsto_angularOrderedLinkInsertion_real_fullMoment ν p ha hw hm i j
    hM hK hcont ht A S hij α hγ htγ hlinks hL hR hfold.leftMargin hfold.rightMargin hfull
    L.value R.value hleft (R.right_realTrace S α hαR) ρ hpos hlim

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
