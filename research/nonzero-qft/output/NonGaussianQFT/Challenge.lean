module

public import NonGaussianQFT.Growth
public import NonGaussianQFT.Power
import NonzeroQFT.GriffithsBox

/-! Proposition B and the auxiliary non-Gaussianity assertion for the
three-dimensional nearest-neighbor Ising model at its critical point. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- One reciprocal integer mesh gives a nonzero OS tangent and a nonzero
connected fourth moment on compact, pairwise separated supports.
Every normalization probe works on this same mesh. -/
theorem CriticalState.exists_fourthTangent (ν : CriticalState) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), FourthTangent ν N μ :=
  ν.hasSupervolumeSusceptibility.exists_fourthTangent

/-- B. Some nonzero QFT tangent has a connected higher correlation at separated supports. -/
theorem exists_non_gaussian_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ ∧ HasSeparatedConnectedMoment μ := by
  obtain ⟨ν⟩ := criticalState_nonempty
  obtain ⟨_, μ, h⟩ := ν.exists_fourthTangent
  exact ⟨ν, μ, h.qft, h.hasSeparatedConnectedMoment⟩

namespace Auxiliary.NonGaussianity

/-- The critical cubic Ising magnetization field has a non-Gaussian subsequential limit. -/
theorem exists_nonGaussian_tangent (ν : CriticalState) (p : NormalizationProbe) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsProbeTangent ν p a μ ∧ HasNonGaussianMarginal μ := by
  obtain ⟨N, _, h⟩ := ν.exists_fourthTangent
  exact ⟨inverseScale N, h.forall_probe p⟩

end Auxiliary.NonGaussianity
end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
