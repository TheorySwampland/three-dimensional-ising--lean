module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! The critical magnetization field in arbitrary positive deterministic units.
The mesh, normalization, law and Wightman reconstruction are parameters, so that
the universal assertions can retain the given weak limit and the entire sequence. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)

/-- A nonzero continuum limit of z(a) M_a. All mixed moments converge on this
same mesh. The reconstructed field uses the OS II moments of this law. -/
structure FieldLimit (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) : Prop where
  mesh : IsVanishingMesh a
  convergence : IsFieldLimit ν atTop a z μ
  nonzero : IsNonzeroLaw μ
  centered : ∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0
  reconstruction : IsWightmanReconstruction μ R

/-- The same limit is non-Gaussian on both sides of Wick rotation. -/
structure NonGaussianLimit (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) : Prop extends FieldLimit ν a z μ R where
  marginal : HasNonGaussianMarginal μ
  negative : HasNegativeFourthCumulants μ
  truncated : HasNonzeroTruncatedFourPoint R.W

end IsingI
end
