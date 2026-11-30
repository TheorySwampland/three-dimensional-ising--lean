module

public import NonzeroQFT.OSLattice
public import NonzeroQFT.OSClusterExtension
public import NonzeroQFT.OSMicroscopicCluster

/-! Reconstruction from spatial clustering of compact real field products. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter
open scoped Topology

/-- The all-order weighted estimate passes to any joint limit along a refining filter. -/
theorem WeightedCorrelationGrowth.fullTestGrowthAlong {ν : CriticalState} {p : NormalizationProbe}
    {a : ℕ → ℝ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hw : WeightedCorrelationGrowth ν.val p a) (ha : ∀ j, 0 < a j)
    (hc : CutoffJointConvergenceAlong ν.val p a M l) (hle : l ≤ atTop) : FullTestGrowth M := by
  obtain ⟨s, D, hs, hD, hb⟩ := hw
  refine ⟨s, D, hs, hD, fun n hn f => le_of_tendsto (hc n f).norm ?_⟩
  filter_upwards [(hb n hn).filter_mono hle] with j hj
  exact norm_cutoffJointMoment_le_weighted ν.val p (a j) s f
    (summable_norm_joint_latticePoint (ha j) n f) _ hj

/-- Construct an OS family once a common joint limit carries Euclidean invariance
and clustering on real tensor products. -/
theorem hasOSMoments_of_joint_geometry {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j))
    (hw : WeightedCorrelationGrowth ν.val p a) (hm : ProbeMomentsConverge ν.val p a μ)
    (hp : LatticeSpinReflectionPositive ν.val)
    (hgeometry : ∀ (l : Filter ℕ) [l.NeBot] (M : MomentDistribution), l ≤ atTop →
      CutoffJointConvergenceAlong ν.val p a M l → RepresentsFieldMoments μ M →
      IsEuclideanInvariant M ∧ RealTensorClustering M) : HasOSMoments μ := by
  obtain ⟨l, hne, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ha.1 hw
  let : l.NeBot := hne
  have H : CutoffJointConvergenceAlong ν.val p a M l := hc
  have hrep := H.representsFieldMoments hle hmag hm
  obtain ⟨hE, hcl⟩ := hgeometry l M hle H hrep
  exact hasOSMoments_of_joint_properties H hrep hE
    (Eventually.of_forall fun j => cutoffOsReflectionPositive hp p (ha.1 j))
    (hcl.compactTestClustering H ha.1 hrep hE)
    (hw.fullTestGrowthAlong ha.1 H hle)

/-- Spatial clustering needs only the covariances of products of compactly supported
real one-field tests. Positive Ising correlations extend that estimate to compact
joint tests. The other geometric inputs act on the same lattice sequence and state. -/
theorem hasOSMoments_of_product_cluster {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j))
    (hw : WeightedCorrelationGrowth ν.val p a) (hm : ProbeMomentsConverge ν.val p a μ)
    (hp : LatticeSpinReflectionPositive ν.val) (hcl : ProbeProductClustering ν.val p a)
    (hInv : ∀ (l : Filter ℕ) [l.NeBot] (M : MomentDistribution), l ≤ atTop →
      CutoffJointConvergenceAlong ν.val p a M l → RepresentsFieldMoments μ M →
      IsEuclideanInvariant M) : HasOSMoments μ := by
  apply hasOSMoments_of_joint_geometry ha hmag hw hm hp
  intro l _ M hle hc hrep
  have hE := hInv l M hle hc hrep
  exact ⟨hE, hcl.realTensorClustering hm hrep hE⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
