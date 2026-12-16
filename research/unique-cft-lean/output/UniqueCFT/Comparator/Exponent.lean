module

public import UniqueCFT.Model.Exponent

/-! The lower bound for the magnetic exponent in the comparator's vocabulary. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

/-- The anomalous dimension is strictly positive whenever the normalization
ratios admit an exponent. No convergence of the field is assumed. -/
theorem spin_exponent_above_free (ν : CriticalState) (p : NormalizationTest)
    (Δ : ℝ) (hΔ : HasScalingExponent ν p Δ) : 1 / 2 < Δ :=
  UniqueCFT.spin_exponent_above_free ν p Δ hΔ

end QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
