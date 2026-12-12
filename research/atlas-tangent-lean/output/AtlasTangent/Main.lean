module

public import AtlasTangent.VarianceNonGaussian

@[expose] public section

namespace ResearchAtlas.Atlas0089IsingSubsequentialQftExistence

open ConstructiveQFT.Model.Ising3D ConstructiveQFT.Model.Ising3D.VarianceNormalizedSubsequentialLimit
open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology

/-- Atlas 89. One deterministic subsequence of the variance-normalized critical Ising field
converges in law and in all moments to a scalar OS field with a positive one-field norm. -/
theorem exists_variance_normalized_subsequential_limit :
    ∃ (ν : ProbabilityMeasure SpinConfiguration) (fStar : RealTest)
      (embed : ℝ → SpinConfiguration → TemperedField) (mesh : ℕ → ℝ)
      (μ : ProbabilityMeasure TemperedField) (M : MomentDistribution)
      (S : OsterwalderSchraderFamily 2),
      IsFreeBoundaryState criticalBeta ν ∧ IsVarianceNormalized ν fStar embed ∧
      (∀ j, 0 < mesh j) ∧ StrictAnti mesh ∧ Tendsto mesh atTop (𝓝 0) ∧
      ConvergesInLawAlong (Filter.map mesh atTop) ν embed μ ∧
      ConvergesInMixedMomentsAlong (Filter.map mesh atTop) ν embed μ ∧
      (∀ f : RealTest, (∫ ω, ω f ∂μ.toMeasure) = 0) ∧
      (∫ ω, (ω fStar) ^ 2 ∂μ.toMeasure) = 1 ∧
      RepresentsFieldMoments M μ S.S ∧ IsEuclideanInvariant M ∧ LinearGrowth S.S ∧
      PolynomialReflectionPositive μ ∧ PolynomialCluster μ ∧
      HasPositiveReflectedPairing μ S.S := by
  obtain ⟨a, μ, ⟨ha, hdec, hzero⟩, ⟨ν, p, embed, M, S, hν, hp, hl, hm, hc, hv,
      ⟨hr, he, hg, hpos, hcl⟩, hpair⟩, _⟩ :=
    ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.VarianceNonGaussian.exists_variance_normalized_non_gaussian_subsequential_limit
  exact ⟨ν, p, embed, a, μ, M, S, hν, hp, ha, hdec, hzero, hl, hm, hc, hv, hr, he,
    hg, hpos, hcl, hpair⟩

end ResearchAtlas.Atlas0089IsingSubsequentialQftExistence
