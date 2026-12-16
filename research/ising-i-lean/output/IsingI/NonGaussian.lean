module

public import IsingI.Existence
public import IsingI.Negative
public import IsingI.WickFour

/-! Non-Gaussianity of the same Euclidean field and its Wightman reconstruction. -/

@[expose] public section
noncomputable section
namespace IsingI

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (inverseScale)

/-- The Euclidean strict sign is tested at ordered positive times. These
evaluations use exactly the kernels of the given Wick pair. -/
theorem truncated_of_negative {μ : FieldLaw} {R : WightmanFamily 2}
    (hR : IsWightmanReconstruction μ R) (h₄ : HasNegativeFourthCumulants μ) :
    HasNonzeroTruncatedFourPoint R.W := by
  obtain ⟨_,E,hr,hw,_⟩ := hR
  exact wick_four_nonzero μ E hr h₄ R hw

/-- The same field law has a non-Gaussian marginal and the fourth-order witnesses
on both sides of Wick rotation. -/
theorem FieldLimit.nonGaussian {ν : CriticalState} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} (h : FieldLimit ν a z μ R)
    (hm : HasNonGaussianMarginal μ) (h₄ : HasNegativeFourthCumulants μ) :
    NonGaussianLimit ν a z μ R :=
  ⟨h, hm, h₄, truncated_of_negative h.reconstruction h₄⟩

/-- B₁ holds for every predetermined critical free state. The chosen multiplier
and sequence produce one law carrying both fourth-order witnesses. -/
theorem exists_non_gaussian_qft_limit_for (ν : CriticalState) :
    ∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
      (μ : FieldLaw) (R : WightmanFamily 2), NonGaussianLimit ν a z μ R := by
  obtain ⟨N,z,μ,h⟩ := exists_bridge_for ν
  obtain ⟨R,hR⟩ := h.reconstruction
  have hq : FieldLimit ν (inverseScale N) z μ R :=
    ⟨h.mesh, h.limit, h.nonzero, h.centered, hR⟩
  exact ⟨inverseScale N, z, μ, R, hq.nonGaussian h.marginal (negative_of_positive_fourth h.fourth)⟩

/-- B₁. Some positive deterministic normalization yields a non-Gaussian quantum field theory. -/
theorem exists_non_gaussian_qft_limit :
    ∃ (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
      (μ : FieldLaw) (R : WightmanFamily 2), NonGaussianLimit ν a z μ R := by
  obtain ⟨ν, _⟩ := exists_bridge
  exact ⟨ν, exists_non_gaussian_qft_limit_for ν⟩

/-- The common-mesh formulation using the current comparator's variance units. -/
theorem exists_non_gaussian_qft_limit_normalized :
    ∃ (ν : CriticalState) (a : ℕ → ℝ), IsVanishingMesh a ∧
      ∀ p : NormalizationTest, ∃ (μ : FieldLaw) (R : WightmanFamily 2),
        IsNonGaussianQFTLimit ν p a μ R := by
  obtain ⟨ν, _⟩ := exists_bridge
  obtain ⟨N,hN⟩ := exists_common_mesh ν
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  refine ⟨ν, inverseScale N, (hN p).choose_spec.subsequential.1, fun q => ?_⟩
  obtain ⟨μ,h⟩ := hN q
  obtain ⟨R,hr⟩ := reconstruct h.fourth.qft.2.1 h.pairing (os_of_selected h.fourth h.cluster)
  have h₄ := negative_of_positive_fourth h.fourth
  exact ⟨μ, R, h.qft hr, h.marginal, h₄, truncated_of_negative hr h₄⟩

end IsingI
end
