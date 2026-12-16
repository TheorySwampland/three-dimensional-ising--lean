module

public import UniqueCFT.Model.UniqueLimit

/-! The critical Ising limit in the original comparator namespace. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

theorem exists_unique_cft_limit (ν : CriticalState) :
    ∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ),
      IsFieldLimit ν (𝓝[>] 0) id z μ ∧ IsNonGaussianQuantumField μ R ∧
      IsNormalizedConformalField μ Δ ∧ ClassifiesNonzeroLimits ν z μ R Δ := by
  exact UniqueCFT.unique_cft_limit ν

end QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
