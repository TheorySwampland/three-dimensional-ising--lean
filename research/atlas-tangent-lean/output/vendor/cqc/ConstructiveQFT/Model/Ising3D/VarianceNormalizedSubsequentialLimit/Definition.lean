module

public import ConstructiveQFT.Model.Ising3D.Definition

/-! # Variance normalization and positivity of the limiting field

Atlas problem 89 fixes the second moment at the probe exp(−|x|²). Its
nonvanishing condition tests a different observable, the norm of a one-field
vector in the reflection-positive quotient. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.VarianceNormalizedSubsequentialLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology BigOperators

noncomputable section

/-- The spin at site x integrated against one lattice cell of volume a³. -/
def cellMagnetization (a : ℝ) (σ : SpinConfiguration) (f : RealTest) (x : Site) : ℝ :=
  a ^ 3 * spinValue σ x * f (latticePoint a x)

/-- The normalization at mesh a is the root second moment of the raw lattice
magnetization at the prescribed Gaussian probe under the critical state ν. -/
def rootSecondMoment (ν : ProbabilityMeasure SpinConfiguration) (a : ℝ) (fStar : RealTest) : ℝ :=
  Real.sqrt (∫ σ, (∑' x, cellMagnetization a σ fStar x) ^ 2 ∂ν.toMeasure)

/-- The Gaussian probe, the positive finite normalizing factors and the
normalized random field at every positive mesh in Atlas problem 89. -/
def IsVarianceNormalized (ν : ProbabilityMeasure SpinConfiguration) (fStar : RealTest)
    (embed : ℝ → SpinConfiguration → TemperedField) : Prop :=
  (∀ x, fStar x = Real.exp (-(∑ i, (x i) ^ 2))) ∧
  ∀ a : ℝ, 0 < a →
    Integrable (fun σ => (∑' x, cellMagnetization a σ fStar x) ^ 2) ν.toMeasure ∧
    0 < rootSecondMoment ν a fStar ∧ Measurable (embed a) ∧
    ∀ (σ : SpinConfiguration) (f : RealTest),
      HasSum (cellMagnetization a σ f) (rootSecondMoment ν a fStar * embed a σ f)

/-- A positive-time compactly supported real test has a strictly positive
reflected two-point function. The tensor of its reflection with itself is
admissible since its two factors have separated time supports. -/
def HasPositiveReflectedPairing (μ : ProbabilityMeasure TemperedField) (S : SchwingerFamily 2) :
    Prop :=
  ∃ (f reflected : RealTest) (tensor : ZeroTest 2 2),
    HasCompactSupport (f : Point 2 → ℝ) ∧ tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧
    (∀ x, reflected x = f (timeReflection 2 x)) ∧
    (∀ x, tensor.val x = ((reflected (x 0) * f (x 1) : ℝ) : ℂ)) ∧
    S 2 tensor = ((∫ ω, ω reflected * ω f ∂μ.toMeasure : ℝ) : ℂ) ∧
    0 < (S 2 tensor).re

end
end ConstructiveQFT.Model.Ising3D.VarianceNormalizedSubsequentialLimit
