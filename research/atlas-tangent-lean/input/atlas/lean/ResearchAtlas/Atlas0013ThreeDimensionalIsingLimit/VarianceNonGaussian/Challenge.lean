module

public import ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.Definition

@[expose] public section

namespace ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.VarianceNonGaussian

open ConstructiveQFT.Model.Ising3D MeasureTheory Filter

/-- Atlas 13, Q-V-NG. One deterministic sequence of meshes yields a variance-normalized
nonzero OS field whose law has a non-Gaussian real Schwartz marginal. -/
theorem exists_variance_normalized_non_gaussian_subsequential_limit :
    ∃ (mesh : ℕ → ℝ) (μ : ProbabilityMeasure TemperedField), IsVanishingMesh mesh ∧
      IsVarianceNormalizedLimit (Filter.map mesh atTop) μ ∧
      NonGaussianConformalScalingLimit.HasNonGaussianMarginal μ := by
  sorry

end ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.VarianceNonGaussian
