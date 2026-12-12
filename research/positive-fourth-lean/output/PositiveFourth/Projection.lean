module

public import PositiveFourth

/-! Corollaries with exactly the three original Comparator names. This module
is separate from the main entry because the old solutions use the same names.
Only the proved strengthening is imported. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- A, by forgetting the fourth-moment information. -/
theorem exists_nonzero_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ := by
  obtain ⟨ν, _, μ, h, _⟩ := exists_positive_fourth_qft_limit
  exact ⟨ν, μ, h.qft⟩

/-- B, with order four and a strictly negative witness on nonnegative tests. -/
theorem exists_non_gaussian_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ ∧ HasSeparatedConnectedMoment μ := by
  obtain ⟨ν, _, μ, h, _⟩ := exists_positive_fourth_qft_limit
  exact ⟨ν, μ, h.qft, h.separated.hasSeparatedConnectedMoment⟩

/-- The tested marginal can be taken to be the normalization probe itself. -/
theorem Auxiliary.NonGaussianity.exists_nonGaussian_tangent (ν : CriticalState)
    (p : NormalizationProbe) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsProbeTangent ν p a μ ∧ HasNonGaussianMarginal μ := by
  obtain ⟨N, μ, _, h⟩ := ν.exists_positiveFourth_all_probes
  obtain ⟨c, _, hp⟩ := h p
  exact ⟨inverseScale N, μ.map (fun ω => c • ω), hp.tangent, p.test,
    hp.not_gaussian p.test p.nonnegative p.nonzero⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
