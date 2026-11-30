module

public import NonzeroQFT.AngularMiddleActual

/-! Rotation from the two-point envelope of one selected Ising field law. The
angular induction and all point insertions are taken on this fixed tangent. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter OsterwalderSchraderAxiom

/-- Rotation induction at a single field law with its separated point insertion
already constructed. The two-point base comes from the native spectral cone. -/
theorem IsProbeTangent.angularGrowth_of_pointInsertionCutoff {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) (hp : ∀ j, 0 < N j)
    {M : MomentDistribution} (hM : RepresentsFieldMoments μ M)
    (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ))
    (hcut : InsertionOS.PointInsertionCutoffEstimate hM hK ht.continuousOn_separatedMollifiedDensity) :
    HasAEAngularGrowth (orderedMollifiedDensity μ) := by
  apply ht.angularGrowth_of_insertion_induction
  · exact ht.mollifiedDensity_twoPoint_planeRotation
  · intro k hprev
    exact (ht.sortedAngularStripsAt_of_pointInsertionCutoff hp hM hK hcut k hprev).generic_mollified

/-- The covariance bound on the limiting two-point measure suffices for the
all-order angular estimate. -/
theorem IsProbeTangent.angularGrowth_of_twoPointEnvelope {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hp : ∀ j, 0 < N j) (henv : HasTwoPointEnvelope μ) :
    HasAEAngularGrowth (orderedMollifiedDensity μ) := by
  obtain ⟨M,hM,hK,hcut⟩ := ht.exists_pointInsertionCutoff_of_envelope hp henv
  exact ht.angularGrowth_of_pointInsertionCutoff hp hM hK hcut

/-- The along-sequence decay bound constructs the two-point envelope and
the insertion calculus on one common joint moment representation. -/
theorem IsProbeTangent.exists_pointInsertionCutoff_of_pointwiseDecay {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hN : StrictMono N) (hp : ∀ j, 0 < N j) (hdecay : SelectedPointwiseDecay ν N) :
    ∃ (M : MomentDistribution) (hM : RepresentsFieldMoments μ M)
      (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ)),
      InsertionOS.PointInsertionCutoffEstimate hM hK ht.continuousOn_separatedMollifiedDensity := by
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hm := ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hl
  have h : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l := hc
  have hM := h.representsFieldMoments hle (Eventually.of_forall
    fun j => isMagnetizationAtMesh (ht.1.1 j)) hm
  have henv := h.hasTwoPointEnvelope_of_pointwiseDecay hle ht.1 hN.tendsto_atTop hdecay hM
  have hK := h.hasMeasurableSeparatedDensity_separatedMollifiedDensity hle ht
  exact ⟨M,hM,hK,InsertionOS.exists_pointInsertion_cutoff_of_envelope hm ht.1.1 henv hM hK _⟩

/-- Along the chosen radii, the previous even rotation identity suffices for
the next sorted angular strip estimate. -/
theorem IsProbeTangent.sortedAngularStripsAt_of_pointwiseDecay {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hN : StrictMono N) (hp : ∀ j, 0 < N j) (hdecay : SelectedPointwiseDecay ν N) (k : ℕ)
    (hprev : SeparatedKernelPlaneInvariant (mollifiedDensity μ) (2*(k+1))) :
    SortedAngularStripsAt (mollifiedDensity μ) (2*(k+2)) := by
  obtain ⟨_,hM,hK,hcut⟩ := ht.exists_pointInsertionCutoff_of_pointwiseDecay hN hp hdecay
  exact ht.sortedAngularStripsAt_of_pointInsertionCutoff hp hM hK hcut k hprev

/-- The angular estimate of the fixed tangent under its along-sequence bound. -/
theorem IsProbeTangent.angularGrowth_of_pointwiseDecay {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hN : StrictMono N) (hp : ∀ j, 0 < N j) (hdecay : SelectedPointwiseDecay ν N) :
    HasAEAngularGrowth (orderedMollifiedDensity μ) := by
  obtain ⟨_,hM,hK,hcut⟩ := ht.exists_pointInsertionCutoff_of_pointwiseDecay hN hp hdecay
  exact ht.angularGrowth_of_pointInsertionCutoff hp hM hK hcut

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
