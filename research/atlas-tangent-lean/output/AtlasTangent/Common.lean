module

public import AtlasTangent.Clustering
public import AtlasTangent.Convergence
public import AtlasTangent.Normalization
public import AtlasTangent.Reflection
public import ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit.Definition

/-! A single law in the prescribed Gaussian units. -/

@[expose] public section
noncomputable section
namespace AtlasTangent

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter
open ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit

/-- Interpret the common positive-test limit in the original Atlas vocabulary.
The OS family evaluates the same distributions that represent the moments. -/
theorem atlasLimit {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (h : PositiveFourthLimit ν gaussianProbe N μ)
    (hcl : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ) :
    IsVarianceNormalizedLimit (Filter.map (inverseScale N) atTop) μ := by
  obtain ⟨M, S, hr, he, hs, hg⟩ := h.qft.2.2.1
  have ha := h.tangent.1.1
  exact ⟨ν.val, gaussianProbe.test, normalizedMagnetization ν.val gaussianProbe, M, S,
    criticalFreeBoundary ν, varianceNormalized ν, inLaw h.tangent, inMixedMoments ha h.moments,
    h.qft.2.1, h.normalized.2.2,
    ⟨⟨fun n f => (hr n f).2, hs⟩, he, hg,
      polynomialReflectionPositive (ν := ν) ha h.moments, hcl⟩,
    positiveReflectedPairing (S := S) hr hs h.qft.2.2.2⟩

/-- Fix the common sequence once. In Gaussian units the strict fourth
inequality still holds on every nonzero nonnegative test, in particular
on the normalization probe, and the separated witness is retained. -/
theorem exists_common (ν : CriticalState) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw),
      PositiveFourthLimit ν gaussianProbe N μ ∧
      IsVanishingMesh (inverseScale N) ∧
      IsVarianceNormalizedLimit (Filter.map (inverseScale N) atTop) μ := by
  obtain ⟨N, μ, ht, hb, hd⟩ := exists_tangent_with_decay ν
  obtain ⟨c, _, h⟩ := changeProbe ht hb gaussianProbe
  exact ⟨N, μ.map (fun ω => c • ω), h, ⟨h.tangent.1.1, h.decreasing, h.tangent.1.2⟩,
    atlasLimit h (polynomialCluster_smul (polynomialCluster ht hd) c)⟩

end AtlasTangent
end
