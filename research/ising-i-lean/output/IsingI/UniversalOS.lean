module

public import IsingI.OSBridge
public import NonzeroQFT.SelectedLimit
import IsingI.Cluster
import IsingI.Contact
import IsingI.PositivePair
import IsingI.UniversalCluster
import NonGaussianQFT.Sliding.Actual
import NonzeroQFT.BalancedRotation

/-! Every convergent selection-probe sequence has the required Euclidean
moments. The field law is fixed before passing to a refining filter to
represent its joint moments. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter MeasureTheory

variable {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}

/-- The spin-flip symmetry at each mesh passes to the first moment of the law. -/
theorem centered_of_selection (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    ∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0 :=
  hm.centered fun f => Eventually.of_forall fun j =>
    (probeFieldLaw_centered ν selectionProbe (ht.1.1 j) f).2

/-- The sliding infrared bound gives angular control along the original radii.
The absence of contact mass extends rotation invariance off the diagonals to
all compact product moments of the prescribed law. -/
theorem properRotation_of_selection (hN : StrictMono N) (hp : ∀ j, 0 < N j)
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    ProperRotationMoments μ := by
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hl
  have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l := hc
  have hrep := hconv.representsFieldMoments hle
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hm
  have hd := hconv.hasMeasurableSeparatedDensity_orderedMollifiedDensity hle ht
  have hdecay := ν.selectionSlidingInfrared.selectedPointwiseDecay ν.boxAverageBound hN.tendsto_atTop
  have hg := ht.angularGrowth_of_pointwiseDecay hN hp hdecay
  have hsep : SeparatedRotationInvariant M :=
    hg.rotation_invariant_on_separated_tests hd hconv ht.1.1
  exact hsep.properRotationMoments (noDiagonalMass_of_selection hN hp hle hconv) hrep

/-- The same moment distributions satisfy the full Schwartz cluster condition
and the growth estimate required for forward reconstruction. -/
theorem hasOSMoments_of_selection (hN : StrictMono N) (hp : ∀ j, 0 < N j)
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    QFTModel.Ising3D.QuantumFieldTheory.HasOSMoments μ := by
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hrot := properRotation_of_selection hN hp ht hm
  have hos := ht.hasOSMoments_of_infrared_and_rotation hN.tendsto_atTop hw hm
    ν.selectionSlidingInfrared hrot
  have hcl := universalPolynomialCluster hN hp ht hm
  exact hasOSMoments_of_cluster hos fun _ _ hr he hs _ => schwartzCluster hr he hs hcl

/-- Use positive deterministic field units on the given mesh. All Euclidean
conditions, including a positive reflected pairing, hold for the same law. -/
theorem euclideanScalingLimit_of_selection (hN : StrictMono N) (hp : ∀ j, 0 < N j)
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    QFTModel.Ising3D.QuantumFieldTheory.IsEuclideanScalingLimit ν μ := by
  have hpair := ht.hasPositiveReflectedPairing hN hp hm
  obtain ⟨z, hz⟩ := ht.exists_isFieldLimit hm
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hpair
  exact ⟨⟨inverseScale N, z, ht.1, hz⟩, centered_of_selection ht hm,
    hasOSMoments_of_selection hN hp ht hm, hpair⟩

open scoped Topology in
/-- The weak limit alone suffices for reciprocal integer meshes, even with
repeated radii. A strictly increasing subsequence establishes properties of
the fixed law. Moment convergence and the field units use the full sequence. -/
theorem euclidean_of_inverseScale
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) :
    ProbeMomentsConverge ν selectionProbe (inverseScale N) μ ∧
      QFTModel.Ising3D.QuantumFieldTheory.IsEuclideanScalingLimit ν μ := by
  have hp (j : ℕ) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hm := ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)
  have hmesh : Tendsto (inverseScale N) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.1.2, Eventually.of_forall ht.1.1⟩
  have hdiv : Tendsto N atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    simpa only [Function.comp_def, inverseScale, inv_inv] using tendsto_inv_nhdsGT_zero.comp hmesh
  obtain ⟨k, hk, hNk⟩ := strictMono_subseq_of_tendsto_atTop hdiv
  have hp' (j : ℕ) : 0 < (N ∘ k) j := hp (k j)
  have ht' : IsProbeTangent ν selectionProbe (inverseScale (N ∘ k)) μ :=
    ⟨isMesh_inverseScale hNk hp', ht.2.comp hk.tendsto_atTop⟩
  have hm' : ProbeMomentsConverge ν selectionProbe (inverseScale (N ∘ k)) μ :=
    fun n f => ⟨(hm n f).1, fun j => (hm n f).2.1 (k j), (hm n f).2.2.comp hk.tendsto_atTop⟩
  have hE := euclideanScalingLimit_of_selection hNk hp' ht' hm'
  obtain ⟨z, hz⟩ := ht.exists_isFieldLimit hm
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hE.2.2.2
  exact ⟨hm, ⟨inverseScale N, z, ht.1, hz⟩, hE.2⟩

end IsingI
end
