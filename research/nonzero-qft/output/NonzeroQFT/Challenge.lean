module

public import NonzeroQFT.Center
public import NonzeroQFT.HermiteCompactness
public import NonzeroQFT.SelectionGibbs
public import NonzeroQFT.MomentWeighted
public import NonzeroQFT.MomentNormalization
public import NonzeroQFT.OSLattice
public import NonzeroQFT.ProbeLimit
public import NonzeroQFT.ReflectionBox
public import NonzeroQFT.Selection
public import NonzeroQFT.WickGrowth

/-! Proposition A at the pinned comparator revision, conditional on its outstanding lattice and analytic estimates. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped Topology

/-- A critical magnetization subsequence gives a nonzero scalar OS family.
The explicit inputs concern two-point estimates, weighted cutoff moments, and the analytic estimates on joint tests. -/
theorem exists_nonzero_qft_limit
    (hmms : ∀ ν : CriticalState, SelectionMMS ν)
    (hbubble : ∀ ν : CriticalState, ¬ Summable (fun x : Site => spinCorrelation ν x ^ 2))
    (hwick : HasFreeBoxWickBound criticalBeta)
    (hgeometry : ∀ (ν : CriticalState) (N : ℕ → ℕ) (μ : FieldLaw), StrictMono N → (∀ j, 0 < N j) →
      IsProbeTangent ν selectionProbe (inverseScale N) μ →
      HasPositiveReflectedPairing μ →
      VanishingEuclideanDefect ν selectionProbe (inverseScale N) ∧
        AsymptoticCutoffClustering ν selectionProbe (inverseScale N)) :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ := by
  obtain ⟨ν⟩ := criticalState_nonempty
  have hs := SelectionInput.of_mms_bubble (hmms ν) (hbubble ν)
  obtain ⟨N, μ, hN, hp, ht, hm, hpair⟩ := exists_positive_probe_tangent ν hs
    (fun _ h => isMagnetizationAtMesh (inv_pos.mpr (Nat.cast_pos.mpr h))) ν.exists_probeTangent_inverseScale
    (fun N _ hN hp ht => ht.probeMomentsConverge ((hwick.weightedCorrelationGrowth ν N hp).uniformProbeMomentBounds ht.1.1))
  have hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (inverseScale N j) :=
    Eventually.of_forall (fun j => isMagnetizationAtMesh (ht.1.1 j))
  obtain ⟨z, hz⟩ := ht.exists_isFieldLimit hm hmag hpair
  refine ⟨ν, μ, ⟨inverseScale N, z, ht.1, hz⟩, ?_, ?_, hpair⟩
  · exact hm.centered fun f => Eventually.of_forall fun j =>
      (probeFieldLaw_centered ν selectionProbe (ht.1.1 j) f).2
  · obtain ⟨hsym, hcluster⟩ := hgeometry ν N μ hN hp ht hpair
    exact hasOSMoments_of_lattice_input ht.1 hmag (hwick.weightedCorrelationGrowth ν N hp)
      ⟨ν.property.spin_reflection_positive, hsym, hcluster⟩ hm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
