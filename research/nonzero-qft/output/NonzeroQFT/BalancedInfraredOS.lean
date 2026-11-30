module

public import NonzeroQFT.BalancedInfrared
public import NonzeroQFT.SelectedLimit

/-! Spatial clustering and reconstruction need a uniform decay estimate only
along the meshes used to construct the tangent. -/

@[expose] public section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter

/-- The selected pointwise estimate implies the clustering input along the same tangent. -/
theorem IsProbeTangent.hasOSMoments_of_pointwiseDecay_and_rotation
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) (hN : Tendsto N atTop atTop)
    (hw : WeightedCorrelationGrowth ν selectionProbe (inverseScale N))
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ)
    (hdecay : SelectedPointwiseDecay ν N) (hrot : ProperRotationMoments μ) : HasOSMoments μ :=
  ht.hasOSMoments_of_clipped_cluster hw hm
    (clippedProbeProductClustering_of_pointwiseDecay ν hN hdecay) hrot

/-- A uniform pointwise decay bound along the selected meshes suffices for the
rotationally invariant limit to satisfy the pinned QFT predicate. -/
theorem IsProbeTangent.isQFTTangent_of_pointwiseDecay_and_rotation
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) (hN : Tendsto N atTop atTop)
    (hp : ∀ j, 0 < N j) (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ)
    (hpair : HasPositiveReflectedPairing μ) (hdecay : SelectedPointwiseDecay ν N)
    (hrot : ProperRotationMoments μ) : IsQFTTangent ν μ :=
  ht.isQFTTangent_of_clipped_cluster_and_rotation hp hm hpair
    (clippedProbeProductClustering_of_pointwiseDecay ν hN hdecay) hrot

/-- Reconstruction applies along a diverging sequence with a bounded future
squared susceptibility ratio and proper rotational invariance. -/
theorem IsProbeTangent.isQFTTangent_of_futureSquaredRatio_and_rotation
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) (hN : Tendsto N atTop atTop)
    (hp : ∀ j, 0 < N j) (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ)
    (hpair : HasPositiveReflectedPairing μ) (hfuture : FutureSusceptibilitySquaredRatio ν N)
    (hrot : ProperRotationMoments μ) : IsQFTTangent ν μ :=
  ht.isQFTTangent_of_pointwiseDecay_and_rotation hN hp hm hpair
    (hfuture.selectedPointwiseDecay hN) hrot

end ConstructiveQFT.Model.Ising3D.ScalingLimit
