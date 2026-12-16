module

public import IsingI.UniversalFourth
public import IsingI.Uniqueness
public import IsingI.Gap
public import IsingI.Window.Transfer
import NonzeroQFT.Magnetization

/-! Non-Gaussianity of every nonzero weak limit. The mesh and field
normalization are fixed parameters, including in the conclusion. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)

/-- Every reconstruction of the same limit has both fourth-order witnesses. -/
theorem FieldLimit.toNonGaussian {ν : CriticalState} {a : ℕ → ℝ}
    {z : ℝ → NormalizationFactor} {μ : FieldLaw} {R : WightmanFamily 2}
    (h : FieldLimit ν a z μ R) : NonGaussianLimit ν a z μ R := by
  have h₄ := Window.negative_of_gap h.mesh h.convergence h.nonzero (fourth_cumulant_gap ν)
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  exact h.nonGaussian ⟨p.test, non_gaussian_at_test h.centered h₄ p⟩ h₄

/-- B₂. A general positive deterministic normalization is permitted.
The entire original sequence has convergent mixed moments. -/
theorem every_subsequential_limit_is_non_gaussian_qft (ν : CriticalState)
    (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw)
    (ha : IsVanishingMesh a) (hw : IsWeakFieldLimit ν atTop a z μ) (hn : IsNonzeroLaw μ) :
    ∃ R : WightmanFamily 2, NonGaussianLimit ν a z μ R :=
  let ⟨R, h⟩ := every_subsequential_limit_is_qft ν a z μ ha hw hn
  ⟨R, h.toNonGaussian⟩

/-- No measurability or integrability premise is needed in addition to weak
convergence on the positive mesh. Uniqueness is relative to this fixed μ. -/
theorem unique_non_gaussian_reconstruction (ν : CriticalState)
    (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw) (ha : IsVanishingMesh a)
    (hw : Tendsto (fun j => rescaledFieldLaw ν (a j) (z (a j))) atTop (𝓝 μ))
    (hn : IsNonzeroLaw μ) :
    ∃! R : WightmanFamily 2, NonGaussianLimit ν a z μ R := by
  have hmesh : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j) := Eventually.of_forall
    fun j => ConstructiveQFT.Model.Ising3D.ScalingLimit.isMagnetizationAtMesh (ha.1 j)
  obtain ⟨R, hR⟩ := every_subsequential_limit_is_non_gaussian_qft ν a z μ ha ⟨hmesh, hw⟩ hn
  exact ⟨R, hR, fun _ hT => reconstruction_eq hR.reconstruction hT.reconstruction⟩

theorem every_subsequential_limit_is_non_gaussian_qft_normalized (ν : CriticalState)
    (p : NormalizationTest) (a : ℕ → ℝ) (μ : FieldLaw)
    (h : IsSubsequentialScalingLimit ν p a μ) :
    ∃ R : WightmanFamily 2, IsNonGaussianQFTLimit ν p a μ R :=
  every_subsequential_limit_is_non_gaussian_qft_normalized_of_bubble ν (uniformBubble ν) p a μ h

end IsingI
end
