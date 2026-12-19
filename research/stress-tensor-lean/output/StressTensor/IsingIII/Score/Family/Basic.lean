module

public import StressTensor.IsingIII.Score.Gram

/-! Common finite magnetic test families for the entropy and power
estimates. Their size, separation and normalization are fixed before
the lattice spacing starts tending to zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

/-- A nonnegative compact magnetic test. Its mass can vary with scale. -/
def PositiveTest (f : RealTest) : Prop :=
  HasCompactSupport (f : Point 2 → ℝ) ∧ ∀ x, 0 ≤ f x

/-- Uniform bounds in continuum magnetic units for a family of pair tests. -/
structure GoodFamily (μ : FieldLaw) (Δ : ℝ) (v : Fin 3 → RealTest) (c B : ℝ)
    {m : ℕ} (F G : Fin m → RealTest) : Prop where
  left : ∀ i, PositiveTest (F i)
  right : ∀ i, PositiveTest (G i)
  row_left : ∀ i, ∑ j, |mixedMoment μ ![F i, F j]| ≤ B
  row_right : ∀ i, ∑ j, |mixedMoment μ ![G i, G j]| ≤ B
  covariance : (∑ i, ∑ j, gram μ (F i) (G i) (F j) (G j)) ≤ (m : ℝ) * B
  lower : c ≤ |(m : ℝ)⁻¹ * ∑ i, response μ Δ v (F i) (G i)|

variable {Ω : Type} [MeasurableSpace Ω] {m : ℕ}

/-- Absolute row bound for the uncentered second moments. -/
def RowBound (ρ : Measure Ω) (X : Fin m → Ω → ℝ) (B : ℝ) : Prop :=
  ∀ i, ∑ j, |∫ ω, X i ω * X j ω ∂ρ| ≤ B

/-- Center the mean of the pair products using the law being tested. -/
def average (ρ : Measure Ω) (X Y : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i, (X i ω * Y i ω - ∫ w, X i w * Y i w ∂ρ)

/-- Continuum smeared magnetic readings. -/
def fieldRead (f : RealTest) (φ : TemperedField) : ℝ := φ f

/-- Original lattice readings, with the witness's normalization. -/
def meshRead (z : ℝ → NormalizationFactor) (a : ℝ) (f : RealTest) (σ : SpinConfiguration) : ℝ :=
  (z a : ℝ) * rawMagnetization a σ f

end StressTensor.IsingIII.Score
end
