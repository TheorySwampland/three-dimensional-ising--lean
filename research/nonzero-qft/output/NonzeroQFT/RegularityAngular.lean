module

public import NonzeroQFT.Regularity
public import NonzeroQFT.AngularAEComparison
public import NonzeroQFT.SelectedLimit
import NonzeroQFT.CurrentStep
import NonzeroQFT.WickGrowth

/-! The angular hypothesis in terms of the canonical kernel of the tangent law. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory

/-- On a common reciprocal-mesh limit the law's canonical ordered density represents every
compact separated test of the limiting joint moments. -/
theorem CutoffJointConvergenceAlong.hasMeasurableSeparatedDensity_orderedMollifiedDensity
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw} {M : MomentDistribution}
    {l : Filter ℕ} [l.NeBot] (hc : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l)
    (hle : l ≤ atTop) (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) :
    HasMeasurableSeparatedDensity M (orderedMollifiedDensity μ) := by
  have hp (j : ℕ) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hm := ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)
  have hrep := hc.representsFieldMoments hle
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hm
  obtain ⟨K,hK⟩ := hc.exists_measurableSeparatedDensity hle ht.1
  refine hK.of_orderedMollifiedDensity (fun n => ?_) ht.continuousOn_mollifiedDensity
  obtain ⟨ρ,hρ⟩ := hc.exists_jointMeasure ht.1.1 n
  exact hρ.mollifiedDensity_ae_eq_of_hasMeasurableSeparatedDensity hrep
    (absolutelyContinuous_injective_of_separated_le ρ
      (hc.measure_le_on_separated_region hle ht.1 hρ)) hK

/-- The remaining angular interpolation and growth requirement is a condition on the
selected tangent law itself, evaluated on its canonical separated moment density. -/
def SelectedMollifiedAngularEstimate (ν : CriticalState) : Prop :=
  ∀ (N : ℕ → ℕ), StrictMono N → (∀ j, 0 < N j) → SusceptibilityRecords ν N →
    ∀ μ : FieldLaw, IsProbeTangent ν selectionProbe (inverseScale N) μ → HasPositiveReflectedPairing μ →
      HasAEAngularGrowth (orderedMollifiedDensity μ)

/-- The law-only estimate is equivalent to testing every measurable version of the joint
density for every filter giving the same tangent. -/
theorem selectedMollifiedAngularEstimate_iff (ν : CriticalState) :
    SelectedMollifiedAngularEstimate ν ↔
    ∀ (N : ℕ → ℕ), StrictMono N → (∀ j, 0 < N j) → SusceptibilityRecords ν N →
      ∀ μ : FieldLaw, IsProbeTangent ν selectionProbe (inverseScale N) μ → HasPositiveReflectedPairing μ →
      ∀ (l : Filter ℕ) [l.NeBot] (M : MomentDistribution), l ≤ atTop →
        CutoffJointConvergenceAlong ν selectionProbe (inverseScale N) M l →
        ∀ K : CorrelationKernel, HasMeasurableSeparatedDensity M K → HasAEAngularGrowth K := by
  constructor
  · intro h N hN hp hr μ ht hpair l hl M hle hc K hK
    exact ((hc.hasMeasurableSeparatedDensity_orderedMollifiedDensity hle ht).aeAngularGrowth_iff hK).mp
      (h N hN hp hr μ ht hpair)
  · intro h N hN hp hr μ ht hpair
    have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
    obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
    let : l.NeBot := hl
    have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l := hc
    exact h N hN hp hr μ ht hpair l M hle hconv _ (hconv.hasMeasurableSeparatedDensity_orderedMollifiedDensity hle ht)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
