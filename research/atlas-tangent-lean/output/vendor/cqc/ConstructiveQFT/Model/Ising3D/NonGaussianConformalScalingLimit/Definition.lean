module

public import ConstructiveQFT.Model.Ising3D.Definition
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! The power-normalized cubic Ising magnetization and the conformal covariance
of its smooth off-diagonal kernels in Atlas problem 13. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.NonGaussianConformalScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology BigOperators

noncomputable section

export ConstructiveQFT.Model.Ising3D
  (Site box BoxConfig localSpin weight criticalBeta SpinConfiguration boxCylinderProbability
   IsFreeBoundaryState RealTest TemperedField latticePoint spinValue MomentDistribution
   RepresentsFieldMoments)

/-- Each insertion carries the volume a³ and spin renormalization c a^(-Δ).
The open problem asks for Δ in (1/2,1). -/
def IsLatticeMagnetization (Δ c : ℝ) (embed : ℝ → SpinConfiguration → TemperedField) : Prop :=
  ∀ a : ℝ, 0 < a → Measurable (embed a) ∧ ∀ (σ : SpinConfiguration) (f : RealTest),
    HasSum (fun x : Site => c * a ^ (3 - Δ) * spinValue σ x * f (latticePoint a x))
      (embed a σ f)

/-- Weak convergence as the mesh tends to zero through all positive real values. -/
def ConvergesInLaw (ν : ProbabilityMeasure SpinConfiguration)
    (embed : ℝ → SpinConfiguration → TemperedField) (μ : ProbabilityMeasure TemperedField) : Prop :=
  ConvergesInLawAlong (𝓝[>] (0 : ℝ)) ν embed μ

/-- Mixed-moment convergence through all positive meshes. -/
def ConvergesInMixedMoments (ν : ProbabilityMeasure SpinConfiguration)
    (embed : ℝ → SpinConfiguration → TemperedField) (μ : ProbabilityMeasure TemperedField) : Prop :=
  ConvergesInMixedMomentsAlong (𝓝[>] (0 : ℝ)) ν embed μ

/-- One real test has a non-Gaussian marginal, including comparison with variance zero. -/
def HasNonGaussianMarginal (μ : ProbabilityMeasure TemperedField) : Prop :=
  ∃ f : RealTest, ∀ (mean : ℝ) (variance : NNReal),
    μ.toMeasure.map (fun ω : TemperedField => ω f) ≠ ProbabilityTheory.gaussianReal mean variance

/-- Real kernels indexed by the number and positions of field insertions. -/
abbrev Kernel : Type := (n : ℕ) → Config 2 n → ℝ

/-- Euclidean norm for the conformal factor and the two-point normalization. -/
def length (v : Point 2) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- Similarities and unit inversion generate the full Möbius group. The
inversion identity is tested away from the pole, with metric factor |x|⁻². -/
def Conformal (Δ : ℝ) (K : Kernel) : Prop :=
  ∀ n (x : Config 2 n), Function.Injective x →
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      K n (fun i => r • Q.mulVec (x i) + v) = r ^ (-(n : ℝ)*Δ) * K n x) ∧
    ((∀ i, x i ≠ 0) → K n (fun i => (length (x i)^2)⁻¹ • x i) =
      (∏ i, length (x i) ^ (2*Δ)) * K n x)

/-- Away from coincidences a smooth kernel gives the full moment distribution by integration. -/
def Represents (K : Kernel) (M : MomentDistribution) : Prop :=
  ∀ n, ContDiffOn ℝ (↑(⊤ : ENat) : WithTop ENat) (K n) {x | Function.Injective x} ∧
    ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
      Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) →
      Integrable (fun x => (K n x : ℂ) * f x) ∧ M n f = ∫ x, (K n x : ℂ) * f x

end
end ConstructiveQFT.Model.Ising3D.NonGaussianConformalScalingLimit
