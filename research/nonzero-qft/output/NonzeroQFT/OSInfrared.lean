module

public import NonzeroQFT.EuclideanProduct
public import NonzeroQFT.OSCutoffClip
public import NonzeroQFT.OSClusterUnclip
public import NonzeroQFT.OSProductLimit
public import NonzeroQFT.ReflectionBox
public import NonzeroQFT.SelectionSusceptibility

/-! Reconstruction from cutoff covariance estimates and rotations of real field moments. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter

/-- Bounded clipped cutoff covariances and Euclidean invariance of the constructed
joint distributions suffice to perform reconstruction along the selected tangent. -/
theorem IsProbeTangent.hasOSMoments_of_clipped_cluster_invariant
    {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (ht : IsProbeTangent ν.val p a μ) (hw : WeightedCorrelationGrowth ν.val p a)
    (hm : ProbeMomentsConverge ν.val p a μ) (hclip : ClippedProbeProductClustering ν.val p a)
    (hInv : ∀ (l : Filter ℕ) [l.NeBot] (M : MomentDistribution), l ≤ atTop →
      CutoffJointConvergenceAlong ν.val p a M l → RepresentsFieldMoments μ M →
      IsEuclideanInvariant M) : HasOSMoments μ := by
  apply hasOSMoments_of_joint_geometry (ν := ν) ht.1
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hw hm
    ν.property.spin_reflection_positive
  intro l _ M hle hc hrep
  have hi := hInv l M hle hc hrep
  exact ⟨hi, (hclip.probeProductClustering ht hm hrep hi).realTensorClustering hm hrep hi⟩

/-- For a tangent in the critical free state, clustering of bounded clipped lattice
observables and proper rotations of compactly smeared field moments suffice for OS. -/
theorem IsProbeTangent.hasOSMoments_of_clipped_cluster
    {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (ht : IsProbeTangent ν.val p a μ) (hw : WeightedCorrelationGrowth ν.val p a)
    (hm : ProbeMomentsConverge ν.val p a μ) (hclip : ClippedProbeProductClustering ν.val p a)
    (hrot : ProperRotationMoments μ) : HasOSMoments μ := by
  apply ht.hasOSMoments_of_clipped_cluster_invariant hw hm hclip
  intro l _ M hle hc _
  exact hrot.euclideanInvariant ν p ht.1 hw hm hle hc

/-- The relative infrared bound and a comparison of point correlations to the box average give spatial
clustering of the selected Ising tangent. Only proper rotations are supplied on the
limiting field moments. -/
theorem IsProbeTangent.hasOSMoments_of_boxAverage_and_rotation
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (hN : Tendsto N atTop atTop)
    (hw : WeightedCorrelationGrowth ν.val selectionProbe (fun j => (N j : ℝ)⁻¹))
    (hm : ProbeMomentsConverge ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (hbox : HasBoxAverageBound ν) (hIR : SelectionSlidingInfrared ν)
    (hrot : ProperRotationMoments μ) : HasOSMoments μ :=
  ht.hasOSMoments_of_clipped_cluster hw hm
    (clippedProbeProductClustering_of_boxAverage ν hbox hIR hN) hrot

/-- The relative infrared bound and the lattice correlation comparison give spatial
clustering of the selected Ising tangent. Only proper rotations are supplied on the
limiting field moments. -/
theorem IsProbeTangent.hasOSMoments_of_infrared_and_rotation
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (hN : Tendsto N atTop atTop)
    (hw : WeightedCorrelationGrowth ν.val selectionProbe (fun j => (N j : ℝ)⁻¹))
    (hm : ProbeMomentsConverge ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (hIR : SelectionSlidingInfrared ν)
    (hrot : ProperRotationMoments μ) : HasOSMoments μ :=
  ht.hasOSMoments_of_boxAverage_and_rotation hN hw hm ν.boxAverageBound hIR hrot

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
