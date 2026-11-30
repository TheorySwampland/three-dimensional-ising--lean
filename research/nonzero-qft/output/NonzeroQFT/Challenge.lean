module

public import NonzeroQFT.AngularMiddleActual
public import NonzeroQFT.AtlasUpperCube
public import NonzeroQFT.BalancedLowerActual
public import NonzeroQFT.BalancedLimit

/-! Proposition A for the critical three-dimensional nearest-neighbor Ising model. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter

/-- Analytic input from §§4–8 of the rotation audit, restricted to susceptibility
records. At positive even orders the actual measurable moment densities admit
entire coordinate-plane angular profiles with the bound (A50). For each target
angle the trace is required at a countable set of angles almost everywhere. -/
def SelectedAngularEstimate (ν : CriticalState) : Prop :=
  ∀ (N : ℕ → ℕ), StrictMono N → (∀ j, 0 < N j) → SusceptibilityRecords ν N →
    ∀ μ : FieldLaw, IsProbeTangent ν selectionProbe (inverseScale N) μ → HasPositiveReflectedPairing μ →
    ∀ (l : Filter ℕ) [l.NeBot] (M : MomentDistribution), l ≤ atTop →
      CutoffJointConvergenceAlong ν selectionProbe (inverseScale N) M l →
      ∀ K : CorrelationKernel, HasMeasurableSeparatedDensity M K → HasAEAngularGrowth K

theorem selectedAngularEstimate_iff_mollified (ν : CriticalState) :
    SelectedAngularEstimate ν ↔ SelectedMollifiedAngularEstimate ν :=
  (selectedMollifiedAngularEstimate_iff ν).symm

/-- Some critical magnetization subsequence reconstructs a nonzero scalar QFT.
The explicit inputs are critical bubble divergence and the sliding-scale infrared
inequality. The angular insertion induction uses the latter estimate. -/
theorem exists_nonzero_qft_limit_of_bubble_and_slidingInfrared
    (hbubble : ∀ ν : CriticalState, ¬ Summable (fun x : Site => spinCorrelation ν x ^ 2))
    (hinfrared : ∀ ν : CriticalState, SelectionSlidingInfrared ν) :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ := by
  obtain ⟨ν⟩ := criticalState_nonempty
  obtain ⟨N, μ, hN, hp, ht, hm, hpair, hr⟩ := ν.exists_reflected_probeTangent (hbubble ν)
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  obtain ⟨l, hne, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hne
  have hjoint : CutoffJointConvergenceAlong ν selectionProbe (inverseScale N) M l := hc
  have hd := hjoint.hasMeasurableSeparatedDensity_orderedMollifiedDensity hle ht
  have angular := selectedHigherAngularEstimate_of_slidingInfrared ν (hinfrared ν)
  have hg := angular.mollified N hN hp hr μ ht hpair
  have hsep : SeparatedRotationInvariant M :=
    hg.rotation_invariant_on_separated_tests hd hjoint ht.1.1
  have hrep := hjoint.representsFieldMoments hle
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hm
  have hrot := hsep.properRotationMoments (hr.noDiagonalMass hN hp hle hjoint) hrep
  exact ⟨ν, μ, ht.isQFTTangent_of_rotation hN hp hm hpair (hinfrared ν) hrot⟩

/-- A. Some critical magnetization subsequence reconstructs a nonzero scalar QFT. -/
theorem exists_nonzero_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ := by
  obtain ⟨ν⟩ := criticalState_nonempty
  obtain ⟨C, _, hC⟩ := exists_boxSusceptibility_quadratic_upper ν
  refine ⟨ν, ν.exists_qftTangent_of_boxSusceptibility_bounds ?_ ⟨C, hC⟩⟩
  refine ⟨1 / 6, by norm_num, 0, fun n _ => ?_⟩
  linarith [boxSusceptibility_linear_lower_critical ν n]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
