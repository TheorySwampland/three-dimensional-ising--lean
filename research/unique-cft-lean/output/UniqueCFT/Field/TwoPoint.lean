module

public import UniqueCFT.Field.TwoPointGeometry
public import UniqueCFT.Field.TwoPointSign
import IsingI.Every
import IsingI.Moments
import NonGaussianQFT.ProbeTransfer

/-! Normalization of the magnetic two-point function on a given weak limit.
The argument uses the first Griffiths inequality and the strict fourth-order
estimate of Ising I. It needs neither uniqueness of this limit nor inversion. -/

@[expose] public section
namespace UniqueCFT

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ProbeMomentsConverge)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {Δ : ℝ}

/-- Griffiths positivity survives weak convergence in variance units, by the
all-moment convergence theorem on the original sequence. -/
theorem mixed_moment_nonneg (hμ : IsSubsequentialScalingLimit ν p a μ)
    {n : ℕ} (f : Fin n → RealTest) (hf : ∀ i x, 0 ≤ f i x) : 0 ≤ mixedMoment μ f := by
  have hm : ProbeMomentsConverge ν (IsingI.asProbe p) a μ :=
    (IsingI.mixed_moments_converge ν p a μ hμ).1
  exact hm.mixedMoment_nonneg hμ.1.1 f hf

/-- For every weak limit in variance units any separated magnetic kernel
takes a strictly positive value at some pair of distinct points. -/
theorem exists_positive_two_point (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    ∃ x y : QFTInfra.Foundation.Point 2, x ≠ y ∧ 0 < K 2 ![x, y] := by
  obtain ⟨_, _, _, hκ, _⟩ :=
    IsingI.every_subsequential_limit_is_non_gaussian_qft_normalized ν p a μ hμ
  exact exists_positive_two_point_of_fourth_sign hK hκ (mixed_moment_nonneg hμ)

/-- A single positive field multiplier gives unit coefficient at every
distinct pair. The moment kernels in all orders use the same multiplier. -/
theorem exists_unit_two_point_of_similarity (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hsim : SimilarityCovariant Δ K) :
    ∃ c : ℝ, 0 < c ∧ HasUnitTwoPointFunction Δ (fun n x => c ^ n * K n x) :=
  hsim.exists_unit_two_point (exists_positive_two_point hμ hK)

/-- Specialization to the full covariance predicate of the comparator. -/
theorem exists_unit_two_point (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hcov : IsConformallyCovariant Δ K) :
    ∃ c : ℝ, 0 < c ∧ HasUnitTwoPointFunction Δ (fun n x => c ^ n * K n x) :=
  exists_unit_two_point_of_similarity hμ hK (fun n x hx => (hcov n x hx).1)

end UniqueCFT
