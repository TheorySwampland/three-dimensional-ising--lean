module

public import UniqueCFT.Limit.Dilation

/-! The scaling-dimension declaration in the namespace of the comparator. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

/-- The lattice standard-deviation ratio and the full law have the same dimension. -/
theorem scaling_limit_has_dimension (ν : CriticalState) (p : NormalizationTest)
    (μ : FieldLaw) (hμ : IsFullScalingLimit ν p μ) :
    ∃ Δ : ℝ, HasScalingExponent ν p Δ ∧ IsScaleCovariant μ Δ :=
  UniqueCFT.scaling_limit_has_dimension ν p μ hμ

end QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
