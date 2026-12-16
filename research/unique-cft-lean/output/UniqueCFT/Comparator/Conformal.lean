module

public import UniqueCFT.Conformal.ObservationBoundPath

/-! The same separated kernels of a scale-covariant lattice limit. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

theorem scale_covariant_limit_is_conformal (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ)
    (μ : FieldLaw) (hμ : IsSubsequentialScalingLimit ν p a μ) (Δ : ℝ)
    (hscale : IsScaleCovariant μ Δ) (K : CorrelationKernel) (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K :=
  UniqueCFT.conformal_of_scale_limit (ν := ν) hμ hscale hK

end QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
