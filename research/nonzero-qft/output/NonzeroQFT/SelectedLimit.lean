module

public import NonzeroQFT.Center
public import NonzeroQFT.ContactMeasure
public import NonzeroQFT.ContactRotation
public import NonzeroQFT.ContactWick
public import NonzeroQFT.CurrentStep
public import NonzeroQFT.HermiteCompactness
public import NonzeroQFT.MomentNormalization
public import NonzeroQFT.MomentWeighted
public import NonzeroQFT.OSInfrared
public import NonzeroQFT.ProbeLimit
public import NonzeroQFT.Selection
public import NonzeroQFT.SelectionSusceptibility
public import NonzeroQFT.WickGrowth

/-! Contact-free moment limits along susceptibility records. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter

/-- At each selected radius N, the ratio χ(r)/χ(N) is bounded by r/N
at every positive radius r ≤ N. This condition survives subsequence extraction. -/
def SusceptibilityRecords (ν : CriticalState) (N : ℕ → ℕ) : Prop :=
  ∀ j r : ℕ, 0 < r → r ≤ N j →
    boxSusceptibility ν r / boxSusceptibility ν (N j) ≤ (r : ℝ) / N j

/-- Critical bubble divergence selects a positive reflected moment and retains
small covariance mass at all smaller scales on the same converging subsequence. -/
theorem CriticalState.exists_reflected_probeTangent (ν : CriticalState)
    (hbubble : ¬ Summable (fun x : Site => spinCorrelation ν x ^ 2)) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), StrictMono N ∧ (∀ j, 0 < N j) ∧
      IsProbeTangent ν selectionProbe (inverseScale N) μ ∧
      ProbeMomentsConverge ν selectionProbe (inverseScale N) μ ∧ HasPositiveReflectedPairing μ ∧
      SusceptibilityRecords ν N :=
  exists_positive_probe_tangent_record ν (SelectionInput.of_bubble hbubble)
    (fun _ h => isMagnetizationAtMesh (inv_pos.mpr (Nat.cast_pos.mpr h)))
    ν.exists_probeTangent_inverseScale
    (fun N _ _ hp ht => ht.probeMomentsConverge
      (((hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp).uniformProbeMomentBounds ht.1.1))

/-- Every refining joint moment limit on these records has uniformly small
pairings with bounded tests localized near the collision diagonals. -/
theorem SusceptibilityRecords.noDiagonalMass {ν : CriticalState} {N : ℕ → ℕ}
    (hr : SusceptibilityRecords ν N) (hN : StrictMono N) (hp : ∀ j, 0 < N j)
    {l : Filter ℕ} [l.NeBot] {M : MomentDistribution} (hle : l ≤ atTop)
    (hc : CutoffJointConvergenceAlong ν selectionProbe (inverseScale N) M l) : NoDiagonalMass M :=
  hc.noDiagonalMass hle (isMesh_inverseScale hN hp).1 fun n R _ hε =>
    (hasFreeBoxWickBound criticalBeta_nonneg).compactContactExclusion ν N hp hN.tendsto_atTop hr n R hε

/-- For each arity, the joint moment measure on a selected record limit is absolutely
continuous, including at the coincidence diagonals. -/
theorem SusceptibilityRecords.exists_jointMeasure_withDensity {ν : CriticalState} {N : ℕ → ℕ}
    (hr : SusceptibilityRecords ν N) (hN : StrictMono N) (hp : ∀ j, 0 < N j)
    {l : Filter ℕ} [l.NeBot] {M : MomentDistribution} (hle : l ≤ atTop)
    (hc : CutoffJointConvergenceAlong ν selectionProbe (inverseScale N) M l) (n : ℕ) :
    ∃ ρ : MeasureTheory.Measure (OsterwalderSchraderAxiom.Config 2 n),
      RepresentsJointMeasure M n ρ ∧ ρ (OsterwalderSchraderAxiom.coincidenceLocus 2 n) = 0 ∧
        MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (separatedJointDensity ρ x)) = ρ :=
  hc.exists_jointMeasure_withDensity hle (isMesh_inverseScale hN hp) (hr.noDiagonalMass hN hp hle hc) n

/-- Cutoff clustering and rotationally invariant compact real moments suffice
to reconstruct the QFT tangent along the same inverse mesh. -/
theorem IsProbeTangent.isQFTTangent_of_clipped_cluster_and_rotation
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hp : ∀ j, 0 < N j) (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ)
    (hpair : HasPositiveReflectedPairing μ)
    (hclip : ClippedProbeProductClustering ν.val selectionProbe (inverseScale N))
    (hrot : ProperRotationMoments μ) : IsQFTTangent ν μ := by
  have hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (inverseScale N j) :=
    Eventually.of_forall (fun j => isMagnetizationAtMesh (ht.1.1 j))
  obtain ⟨z, hz⟩ := ht.exists_isFieldLimit hm hmag hpair
  refine ⟨⟨inverseScale N, z, ht.1, hz⟩, ?_, ?_, hpair⟩
  · exact hm.centered fun f => Eventually.of_forall fun j =>
      (probeFieldLaw_centered ν selectionProbe (ht.1.1 j) f).2
  · exact ht.hasOSMoments_of_clipped_cluster
      ((hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp)
      hm hclip hrot

/-- With the relative infrared estimate and rotationally invariant compact real
moments, the selected tangent satisfies every part of the pinned QFT predicate. -/
theorem IsProbeTangent.isQFTTangent_of_rotation {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) (hN : StrictMono N)
    (hp : ∀ j, 0 < N j) (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ)
    (hpair : HasPositiveReflectedPairing μ) (hIR : SelectionSlidingInfrared ν)
    (hrot : ProperRotationMoments μ) : IsQFTTangent ν μ :=
  ht.isQFTTangent_of_clipped_cluster_and_rotation hp hm hpair
    (clippedProbeProductClustering_of_boxAverage ν ν.boxAverageBound hIR hN.tendsto_atTop) hrot

end ConstructiveQFT.Model.Ising3D.ScalingLimit
