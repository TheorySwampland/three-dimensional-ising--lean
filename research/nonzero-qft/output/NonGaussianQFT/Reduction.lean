module

public import NonGaussianQFT.Detection
public import NonGaussianQFT.ProbeTransfer

/-! A common reciprocal mesh for the separated connected moment and the
non-Gaussian marginal assertion, including changes of normalization probe. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter
open scoped Topology

/-- One mesh works for all the probes. The limiting law may change by
a positive field unit. -/
theorem FourthTangent.forall_probe {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (h : FourthTangent ν N μ) (p : NormalizationProbe) :
    ∃ η : FieldLaw, IsProbeTangent ν p (inverseScale N) η ∧ HasNonGaussianMarginal η := by
  obtain ⟨η, ht, hc, hd⟩ := h.tangent.changeProbe_fourth_ne h.moments h.fourth_ne p
  exact ⟨η, ht, hasNonGaussianMarginal_of_fourth_ne hc hd⟩

/-- Proposition B with the two lattice estimates made explicit. -/
theorem exists_non_gaussian_qft_limit_of_lattice_bounds (ν : CriticalState)
    (hgrowth : HasSupervolumeSusceptibility ν) (hcumulant : HasFourthCumulantBound ν) :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ ∧ HasSeparatedConnectedMoment μ := by
  obtain ⟨_, μ, h⟩ := ν.exists_fourthTangent_of_lattice_bounds hgrowth hcumulant
  exact ⟨ν, μ, h.qft, h.hasSeparatedConnectedMoment⟩

/-- The auxiliary non-Gaussianity assertion, under the same lattice estimates. -/
theorem Auxiliary.NonGaussianity.exists_nonGaussian_tangent_of_lattice_bounds
    (ν : CriticalState) (p : NormalizationProbe)
    (hgrowth : HasSupervolumeSusceptibility ν) (hcumulant : HasFourthCumulantBound ν) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsProbeTangent ν p a μ ∧ HasNonGaussianMarginal μ := by
  obtain ⟨N, _, h⟩ := ν.exists_fourthTangent_of_lattice_bounds hgrowth hcumulant
  exact ⟨inverseScale N, h.forall_probe p⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
