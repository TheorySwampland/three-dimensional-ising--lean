module

public import AtlasTangent.Common
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import NonzeroQFT.GriffithsBox

/-! Transport the critical lattice state and the common Gaussian-probe subsequence
to the current field-law definitions. The strong dual, its Borel structure, and
the pushforward by the rescaled magnetization agree by definition. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (PositiveFourthLimit inverseScale)

/-- Both versions use the same plus-boundary threshold and free cylinders. -/
theorem criticalState_eq :
    CriticalState = ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState := rfl

/-- Keep the original sequence of integer radii. Its reciprocal gives the mesh
for convergence in law and in every mixed moment. -/
structure Bridge (ν : CriticalState) (N : ℕ → ℕ) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) : Prop where
  fourth : PositiveFourthLimit ν AtlasTangent.gaussianProbe N μ
  limit : IsFieldLimit ν atTop (inverseScale N) z μ
  cluster : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ

namespace Bridge

variable {ν : CriticalState} {N : ℕ → ℕ} {z : ℝ → NormalizationFactor} {μ : FieldLaw}

theorem mesh (h : Bridge ν N z μ) : IsVanishingMesh (inverseScale N) :=
  h.fourth.tangent.1

theorem nonzero (h : Bridge ν N z μ) : IsNonzeroLaw μ :=
  h.fourth.nonzero

theorem centered (h : Bridge ν N z μ) :
    ∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0 :=
  h.fourth.qft.2.1

theorem pairing (h : Bridge ν N z μ) : HasPositiveReflectedPairing μ :=
  h.fourth.qft.2.2.2

/-- The normalization probe itself has a non-Gaussian marginal. -/
theorem marginal (h : Bridge ν N z μ) : HasNonGaussianMarginal μ :=
  let p := AtlasTangent.gaussianProbe
  ⟨p.test, h.fourth.not_gaussian p.test p.nonnegative p.nonzero⟩

theorem separated (h : Bridge ν N z μ) : HasSeparatedConnectedMoment μ :=
  h.fourth.separated.hasSeparatedConnectedMoment

/-- The old Schwinger family and its full moment distributions are for this μ. -/
theorem os (h : Bridge ν N z μ) :
    ConstructiveQFT.Model.Ising3D.ScalingLimit.HasOSMoments μ :=
  h.fourth.qft.2.2.1

end Bridge

/-- Retain the polynomial cluster statement from the same Atlas limit. The
positive deterministic multiplier comes from the specified probe tangent. -/
theorem exists_bridge_for (ν : CriticalState) :
    ∃ (N : ℕ → ℕ) (z : ℝ → NormalizationFactor) (μ : FieldLaw), Bridge ν N z μ := by
  obtain ⟨N, μ, h, _, _, _, _, _, _, _, _, _, _, _, _, hOS, _⟩ :=
    AtlasTangent.exists_common ν
  obtain ⟨z, hz⟩ := h.fieldLimit
  exact ⟨N, z, μ, h, hz, hOS.2.2.2.2⟩

theorem exists_bridge :
    ∃ (ν : CriticalState) (N : ℕ → ℕ) (z : ℝ → NormalizationFactor) (μ : FieldLaw),
      Bridge ν N z μ := by
  obtain ⟨ν⟩ := ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalState_nonempty
  exact ⟨ν, exists_bridge_for ν⟩

/-- All conclusions refer to one law and one deterministic normalization. -/
theorem exists_field_limit :
    ∃ (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw),
      IsVanishingMesh a ∧ IsFieldLimit ν atTop a z μ ∧ IsNonzeroLaw μ ∧
      (∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0) ∧
      HasPositiveReflectedPairing μ ∧ HasNonGaussianMarginal μ := by
  obtain ⟨ν, N, z, μ, h⟩ := exists_bridge
  exact ⟨ν, inverseScale N, z, μ, h.mesh, h.limit, h.nonzero, h.centered, h.pairing, h.marginal⟩

/-- A prescribed nonnegative normalization test also works. The field unit
changes by a positive scalar, and the test still detects non-Gaussianity. -/
theorem exists_normalized_limit (ν : CriticalState) (p : NormalizationTest) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsSubsequentialScalingLimit ν p a μ ∧
      MixedMomentsConverge ν p a μ ∧ IsVarianceNormalized p μ ∧
      HasPositiveReflectedPairing μ ∧ HasNonGaussianMarginal μ := by
  obtain ⟨N, μ, _, hall⟩ :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.exists_positiveFourth_all_probes ν
  obtain ⟨c, _, h⟩ := hall ⟨p.test, p.nonnegative, p.nonzero⟩
  exact ⟨inverseScale N, μ.map (fun ω => c • ω), h.tangent, h.moments, h.normalized,
    h.qft.2.2.2, p.test, h.not_gaussian p.test p.nonnegative p.nonzero⟩

end IsingI
end
