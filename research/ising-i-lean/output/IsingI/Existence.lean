module

public import IsingI.Definition
public import IsingI.Bridge
public import IsingI.Probe
public import IsingI.Cluster
public import IsingI.OSBridge
public import IsingI.WickTwo
public import Solution

/-! The forward OS II theorem applied to the moments of the critical magnetization.
No challenge module is imported. -/

@[expose] public section
noncomputable section
namespace IsingI

open MeasureTheory Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (inverseScale)

/-- Reconstruction uses the full Schwartz cluster condition and the moment growth
of this Schwinger family. Uniqueness concerns its Wick partners. -/
theorem reconstruct {μ : FieldLaw}
    (hc : ∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0)
    (hp : HasPositiveReflectedPairing μ) (hos : HasOSMoments μ) :
    ∃ R : WightmanFamily 2, IsWightmanReconstruction μ R := by
  obtain ⟨E, hr⟩ := hos
  obtain ⟨R, hw, hg, hu⟩ :=
    from_schwinger_to_wightman_uniqueness_and_growth E hr.choose_spec.2.2.2
  exact ⟨R, hp, E, hr, hw, hg, hu, wick_one_eq_zero μ hc E hr R hw hu,
    wick_two_ne_zero μ E hr hp R hw⟩

/-- Every selected field in the common construction satisfies precisely the
Schwartz clustering and growth conditions of the reconstruction theorem. -/
theorem os_of_selected {ν : CriticalState}
    {p : ConstructiveQFT.Model.Ising3D.ScalingLimit.NormalizationProbe}
    {N : ℕ → ℕ} {μ : FieldLaw}
    (h : ConstructiveQFT.Model.Ising3D.ScalingLimit.PositiveFourthLimit ν p N μ)
    (hcl : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ) :
    HasOSMoments μ := by
  obtain ⟨M,S,hr,he,hs,hg,hc⟩ := exists_cluster h hcl
  exact ⟨_, schwingerFamilyOf S hr he hs hg hc⟩

theorem Bridge.reconstruction {ν : CriticalState} {N : ℕ → ℕ}
    {z : ℝ → NormalizationFactor} {μ : FieldLaw} (h : Bridge ν N z μ) :
    ∃ R : WightmanFamily 2, IsWightmanReconstruction μ R :=
  reconstruct h.centered h.pairing (os_of_selected h.fourth h.cluster)

/-- A₁ for each predetermined critical free state. -/
theorem exists_nonzero_qft_limit_for (ν : CriticalState) :
    ∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2),
      FieldLimit ν a z μ R := by
  obtain ⟨N,z,μ,h⟩ := exists_bridge_for ν
  obtain ⟨R,hR⟩ := h.reconstruction
  exact ⟨inverseScale N, z, μ, R, h.mesh, h.limit, h.nonzero, h.centered, hR⟩

/-- A₁. Some deterministic normalization yields a nonzero quantum field theory. -/
theorem exists_nonzero_qft_limit :
    ∃ (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
      (μ : FieldLaw) (R : WightmanFamily 2), FieldLimit ν a z μ R := by
  obtain ⟨ν, _⟩ := exists_bridge
  exact ⟨ν, exists_nonzero_qft_limit_for ν⟩

/-- The common-mesh version in the current comparator's units. -/
theorem exists_nonzero_qft_limit_normalized :
    ∃ (ν : CriticalState) (a : ℕ → ℝ), IsVanishingMesh a ∧
      ∀ p : NormalizationTest, ∃ (μ : FieldLaw) (R : WightmanFamily 2),
        IsQFTLimit ν p a μ R := by
  obtain ⟨ν, _⟩ := exists_bridge
  obtain ⟨N,hN⟩ := exists_common_mesh ν
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  refine ⟨ν, inverseScale N, (hN p).choose_spec.subsequential.1, fun q => ?_⟩
  obtain ⟨μ,h⟩ := hN q
  obtain ⟨R,hr⟩ := reconstruct h.fourth.qft.2.1 h.pairing (os_of_selected h.fourth h.cluster)
  exact ⟨μ, R, h.qft hr⟩

end IsingI
end
