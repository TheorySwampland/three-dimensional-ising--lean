module

public import ConstructiveQFT.Model.Ising3D.NonGaussianConformalScalingLimit.Definition
public import ConstructiveQFT.Model.Ising3D.VarianceNormalizedSubsequentialLimit.Definition

/-!
# Continuum limits of the critical Ising magnetization

Atlas 13 and its existence audit use the same free-boundary critical Ising state.
A mesh filter selects either the full cutoff limit or one deterministic sequence.
The OS family and the separated-point kernels both come from the moments of the field law.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit

open ConstructiveQFT.Model.Ising3D ConstructiveQFT.OsterwalderSchraderAxiom
open ConstructiveQFT.Model.Ising3D.NonGaussianConformalScalingLimit
open ConstructiveQFT.Model.Ising3D.VarianceNormalizedSubsequentialLimit
open MeasureTheory Filter
open scoped Topology

/-- A deterministic sequence of positive lattice spacings decreasing strictly to zero. -/
def IsVanishingMesh (mesh : ℕ → ℝ) : Prop :=
  (∀ j, 0 < mesh j) ∧ StrictAnti mesh ∧ Tendsto mesh atTop (𝓝 0)

/-- The full moment distributions of the field restrict to normalized scalar OS
distributions with the OS II cross-order growth bound. Euclidean invariance of the full
distributions, positive-time polynomial reflection positivity and clustering are tested
on the same moments, including overlapping smeared insertions. -/
def HasReconstructibleMoments (μ : ProbabilityMeasure TemperedField) (M : MomentDistribution)
    (S : OsterwalderSchraderFamily 2) : Prop :=
  RepresentsFieldMoments M μ S.S ∧ IsEuclideanInvariant M ∧ LinearGrowth S.S ∧
    PolynomialReflectionPositive μ ∧ PolynomialCluster μ

/-- With amplitude c and exponent Δ, the cubic lattice magnetization converges along L
in law and all mixed moments to a field with a non-Gaussian marginal. M consists of
the tempered moment distributions of precisely this field. -/
def HasPowerNormalizedLimit (L : Filter ℝ) (Δ c : ℝ) (M : MomentDistribution) : Prop :=
  ∃ (ν : ProbabilityMeasure SpinConfiguration) (embed : ℝ → SpinConfiguration → TemperedField)
    (μ : ProbabilityMeasure TemperedField) (S : OsterwalderSchraderFamily 2),
    IsFreeBoundaryState criticalBeta ν ∧ IsLatticeMagnetization Δ c embed ∧
    ConvergesInLawAlong L ν embed μ ∧ ConvergesInMixedMomentsAlong L ν embed μ ∧
    HasNonGaussianMarginal μ ∧ HasReconstructibleMoments μ M S

/-- The distributions M have smooth off-diagonal kernels with scalar-primary weight Δ
under Möbius maps and unit two-point coefficient, as in Atlas 13. -/
def HasConformalKernels (Δ : ℝ) (M : MomentDistribution) : Prop :=
  ∃ K : Kernel, Represents K M ∧ Conformal Δ K ∧
    ∀ x y : Point 2, x ≠ y → K 2 ![x, y] = length (x - y) ^ (-2 * Δ)

/-- The field law at the mesh filter `L` in the variance-normalized follow-up of Atlas 13.
The Gaussian probe has unit second moment, and a compact positive-time probe has positive
reflected norm in the very same limiting Schwinger family. -/
def IsVarianceNormalizedLimit (L : Filter ℝ) (μ : ProbabilityMeasure TemperedField) : Prop :=
  ∃ (ν : ProbabilityMeasure SpinConfiguration) (fStar : RealTest)
    (embed : ℝ → SpinConfiguration → TemperedField) (M : MomentDistribution)
    (S : OsterwalderSchraderFamily 2),
    IsFreeBoundaryState criticalBeta ν ∧ IsVarianceNormalized ν fStar embed ∧
    ConvergesInLawAlong L ν embed μ ∧ ConvergesInMixedMomentsAlong L ν embed μ ∧
    (∀ f : RealTest, (∫ ω, ω f ∂μ.toMeasure) = 0) ∧
    (∫ ω, (ω fStar) ^ 2 ∂μ.toMeasure) = 1 ∧
    HasReconstructibleMoments μ M S ∧ HasPositiveReflectedPairing μ S.S

end ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit
