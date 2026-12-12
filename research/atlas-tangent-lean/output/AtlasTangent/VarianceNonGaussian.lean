module

public import AtlasTangent.Common
import NonzeroQFT.GriffithsBox

@[expose] public section

namespace ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.VarianceNonGaussian

open ConstructiveQFT.Model.Ising3D MeasureTheory Filter

/-- Atlas 13, Q-V-NG. One deterministic sequence of meshes yields a variance-normalized
nonzero OS field whose law has a non-Gaussian real Schwartz marginal. -/
theorem exists_variance_normalized_non_gaussian_subsequential_limit :
    ∃ (mesh : ℕ → ℝ) (μ : ProbabilityMeasure TemperedField), IsVanishingMesh mesh ∧
      IsVarianceNormalizedLimit (Filter.map mesh atTop) μ ∧
      NonGaussianConformalScalingLimit.HasNonGaussianMarginal μ := by
  obtain ⟨ν⟩ := ScalingLimit.criticalState_nonempty
  obtain ⟨N, μ, h, ha, hl⟩ := AtlasTangent.exists_common ν
  let p := AtlasTangent.gaussianProbe
  exact ⟨ScalingLimit.inverseScale N, μ, ha, hl, p.test,
    h.not_gaussian p.test p.nonnegative p.nonzero⟩

end ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.VarianceNonGaussian
