module

public import UniqueCFT.Field.SimilarityLaw
public import UniqueCFT.Field.SimilarityMotion
public import UniqueCFT.Field.SimilarityDilation
import IsingI.Uniqueness
import IsingI.Universal

/-! Similarity covariance of magnetic correlations. The kernel is arbitrary
among all smooth representatives for the prescribed field law. -/

@[expose] public section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {Δ : ℝ} {K : CorrelationKernel}

/-- The Euclidean and dilation identities for the field imply the similarity
law on separated kernels without a choice of density at collisions. -/
theorem similarity_covariant_of_moments
    (he : ∀ M : MomentDistribution, RepresentsFieldMoments μ M → IsEuclideanInvariant M)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    SimilarityCovariant Δ K := by
  intro n x hx Q v r hQ hr
  have hx' : Function.Injective (r • x) := (smul_right_injective (Point 2) hr.ne').comp hx
  have h := (kernel_motion hK he Q hQ v hx').trans (kernel_dilate hs hK hr hx)
  simpa only [Pi.smul_apply, Matrix.mulVec_smul] using h

/-- The moment distributions used in the separated representation are also
the unique ones used for the OS family of the same law. -/
theorem similarity_covariant_of_os (ho : HasOSMoments μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    SimilarityCovariant Δ K := by
  obtain ⟨_, M, hm, he, _⟩ := ho
  refine similarity_covariant_of_moments ?_ hs hK
  intro N hn
  rwa [IsingI.momentDistribution_unique hn hm]

/-- Every scale-covariant variance-normalized limit of the critical Ising
magnetization obeys the full similarity law at distinct insertions. -/
theorem similarity_covariant {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (h : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    SimilarityCovariant Δ K := by
  obtain ⟨_, _, _, _, _, _, E, hE, _⟩ :=
    IsingI.every_subsequential_limit_is_qft_normalized ν p a μ h
  exact similarity_covariant_of_os ⟨E, hE⟩ hs hK

end UniqueCFT
