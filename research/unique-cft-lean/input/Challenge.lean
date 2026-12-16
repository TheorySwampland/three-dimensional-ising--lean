module

public import QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.Definition

/-! The unique conformal scaling limit of the critical Ising magnetization
and separate questions about scaling exponents and covariance. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped BigOperators Topology

/-! ## Unique conformal field theory -/

/-- The full critical magnetization limit is a non-Gaussian CFT in unit
two-point normalization. Every nonzero weak subsequential limit in arbitrary
positive units gives this same theory up to a unique positive field multiplier. -/
theorem exists_unique_cft_limit (ν : CriticalState) :
    ∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ),
      IsFieldLimit ν (𝓝[>] 0) id z μ ∧ IsNonGaussianQuantumField μ R ∧
      IsNormalizedConformalField μ Δ ∧ ClassifiesNonzeroLimits ν z μ R Δ := by
  sorry

/-! ## Scale covariance -/

/-- Some nonzero quantum field obtained as a scaling limit is covariant in law under every positive dilation. -/
theorem exists_scale_covariant_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw) (Δ : ℝ), IsSubsequentialQFTLimit ν μ ∧ IsScaleCovariant μ Δ := by
  sorry

/-- A full variance-normalized field limit determines a scaling exponent from
lattice standard-deviation ratios and transforms with that exponent in law. -/
theorem scaling_limit_has_dimension (ν : CriticalState) (p : NormalizationTest)
    (μ : FieldLaw) (hμ : IsFullScalingLimit ν p μ) :
    ∃ Δ : ℝ, HasScalingExponent ν p Δ ∧ IsScaleCovariant μ Δ := by
  sorry

/-- The scaling dimension is common to all normalization tests. The leading
amplitude in the standard deviation may depend on the test function. -/
theorem exists_power_normalization (ν : CriticalState) :
    ∃ Δ : ℝ, ∀ p : NormalizationTest,
      ∃ amplitude : ℝ, HasPowerLawNormalization ν p Δ amplitude := by
  sorry

/-- The magnetic scaling dimension exceeds the canonical free-scalar value in three
dimensions. Equivalently the anomalous dimension η = 2Δ − 1 is positive. -/
theorem spin_exponent_above_free (ν : CriticalState) (p : NormalizationTest)
    (Δ : ℝ) (hΔ : HasScalingExponent ν p Δ) : 1 / 2 < Δ := by
  sorry

/-! ## Conformal covariance -/

/-- A scale-covariant nonzero quantum field obtained as a scaling limit has conformally covariant correlations at
distinct points with the same scaling dimension. -/
theorem exists_conformal_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw) (Δ : ℝ), IsSubsequentialQFTLimit ν μ ∧ IsConformalField μ Δ := by
  sorry

/-- The separated correlations of a scale-covariant subsequential scaling limit are conformally covariant. -/
theorem scale_covariant_limit_is_conformal (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ)
    (μ : FieldLaw) (hμ : IsSubsequentialScalingLimit ν p a μ) (Δ : ℝ)
    (hscale : IsScaleCovariant μ Δ) (K : CorrelationKernel) (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
