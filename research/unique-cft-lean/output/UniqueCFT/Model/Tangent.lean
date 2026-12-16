module

public import UniqueCFT.Model.Reconstruction
public import UniqueCFT.Limit.Equivalence
public import UniqueCFT.Limit.Dilation
public import UniqueCFT.Field.Similarity
public import UniqueCFT.Field.TwoPoint
public import UniqueCFT.Conformal.Ward
public import UniqueCFT.Conformal.WardTime
public import UniqueCFT.Conformal.Inversion
import IsingI.Auxiliary
import IsingI.Variance

/-! Isolating the two mathematical inputs. At a fixed variance probe one
needs uniqueness of the weak limit and the Ward identity on one actual
limit. Neither a common amplitude nor convergence of point spins is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology ContDiff
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {Δ : ℝ} {K : CorrelationKernel}

/-- An actual variance-normalized limit with a dilation law and a Ward
identity on separated insertions. It may occur on just one sequence. -/
def HasWardLimit (ν : CriticalState) (p : NormalizationTest) : Prop :=
  ∃ (a : ℕ → ℝ) (μ : FieldLaw) (Δ : ℝ) (K : CorrelationKernel),
    IsSubsequentialScalingLimit ν p a μ ∧ IsScaleCovariant μ Δ ∧
    RepresentsSeparatedMoments μ K ∧ WardIdentity Δ K

/-- Smooth kernels are available on every prescribed normalized weak limit. -/
theorem exists_kernel (h : IsSubsequentialScalingLimit ν p a μ) :
    ∃ K : CorrelationKernel, RepresentsSeparatedMoments μ K :=
  EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ h

/-- Ising I already proves all regularity used by the finite transformation. -/
theorem smooth_kernel (h : RepresentsSeparatedMoments μ K) :
    ∀ n, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x} := by
  obtain ⟨_, _, he⟩ := h
  exact fun n => (he n).1

/-- On one actual tangent the separated Ward equations integrate to the
full group law, including inversion away from its pole. -/
theorem conformal_of_ward (h : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hk : RepresentsSeparatedMoments μ K)
    (hw : WardIdentity Δ K) : IsConformallyCovariant Δ K :=
  conformal_of_special (similarity_covariant (ν := ν) h hs hk)
    (hw.special_covariant (smooth_kernel hk))

/-- Distinct times and the single time direction suffice for the full Ward equations. -/
theorem has_ward_limit_of_time (h : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hk : RepresentsSeparatedMoments μ K)
    (hw : TimeWardIdentity Δ K) : HasWardLimit ν p :=
  ⟨a, μ, Δ, K, h, hs, hk,
    hw.ward_identity (smooth_kernel hk) (similarity_covariant (ν := ν) h hs hk)⟩

/-- All nonzero variance tangents are among the limits classified by the
unit two-point field, even when their original spacings are prescribed. -/
theorem HasUniqueCFTLimit.conformal_tangent (h : HasUniqueCFTLimit ν)
    (ht : IsSubsequentialScalingLimit ν p a μ) :
    ∃ Δ, IsConformalField μ Δ := by
  obtain ⟨hn, z, hw⟩ := IsingI.variance_as_weak_limit (ν := ν) ht
  obtain ⟨δ, hall⟩ := h.every_limit
  exact ⟨δ, (hall μ ⟨a, z, ht.1, hw⟩ hn).1⟩

/-- The full comparison in arbitrary units projects to uniqueness in any
given variance unit. -/
theorem HasUniqueCFTLimit.unique_variance (h : HasUniqueCFTLimit ν)
    (p : NormalizationTest) : UniqueVarianceLimit ν p := by
  obtain ⟨_, _, _, _, hl, hq, _, _⟩ := h
  exact (unique_variance_limit_iff_unique_full_limit ν p).mpr
    (unique_full_limit_of_weak hl.1 hq.nonzero)

/-- On a full variance limit all required symmetries except special
conformal covariance follow from the lattice model. -/
theorem full_limit_similarity (hl : IsFullScalingLimit ν p μ) :
    ∃ (Δ : ℝ) (K : CorrelationKernel), HasScalingExponent ν p Δ ∧
      IsScaleCovariant μ Δ ∧ RepresentsSeparatedMoments μ K ∧ SimilarityCovariant Δ K := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht := hl.isSubsequentialScalingLimit (a := a) ⟨hp, hz⟩
  obtain ⟨Δ, hΔ, hs⟩ := scaling_limit_has_dimension ν p μ hl
  obtain ⟨K, hk⟩ := exists_kernel (ν := ν) ht
  exact ⟨Δ, K, hΔ, hs, hk, similarity_covariant (ν := ν) ht hs hk⟩

end UniqueCFT
end
