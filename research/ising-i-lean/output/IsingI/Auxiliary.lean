module

public import IsingI.Universal
import NonzeroQFT.RegularitySeparated
import PositiveFourth.UnitMoment

/-! Relative compactness, the original-sequence moment theorem, Euclidean
fields and non-Gaussian witnesses for the critical three-dimensional model. -/

@[expose] public section
noncomputable section
namespace IsingI

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.Foundation MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (inverseScale IsProbeTangent selectionProbe
  mollifiedDensity separatedJointDensity integral_separatedJointDensity
  mixedMoment_fieldLaw_smul integrable_prod_fieldLaw_smul)

/-- The joint Radon measures supply the density identity at every order,
including zero and odd orders. The mollifier limit is analytic at each
configuration with pairwise distinct sites. -/
private theorem kernel_of_selection {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) :
    RepresentsSeparatedMoments μ (mollifiedDensity μ) := by
  obtain ⟨M, hm, hρ⟩ := ht.exists_separatedJointRepresentation
  refine ⟨M, hm, fun n => ⟨?_, ?_⟩⟩
  · exact fun _ hx =>
      (ht.analyticAt_tendsto_mollifiedDensity_of_injective hx).1.contDiffAt.contDiffWithinAt
  · obtain ⟨ρ, hr, hac⟩ := hρ n
    let : ρ.Regular := hr.1
    intro f hf hd
    obtain ⟨hi, he⟩ := hr.2 f hf
    obtain ⟨hi', he'⟩ := integral_separatedJointDensity hac f hi hd
    have ha : (fun x => (separatedJointDensity ρ x : ℂ) * f x) =ᵐ[volume]
        fun x => (mollifiedDensity μ n x : ℂ) * f x := by
      filter_upwards [hr.mollifiedDensity_ae_eq hm hac] with x hx
      rw [hx]
    exact ⟨hi'.congr ha, he.trans (he'.trans (integral_congr_ae ha))⟩

/-- Changing field units multiplies both the joint moment distribution
and the separated kernel of order n by the same n-th power. -/
theorem kernel_scale {μ : FieldLaw} {K : CorrelationKernel}
    (h : RepresentsSeparatedMoments μ K) (c : ℝ) :
    RepresentsSeparatedMoments (μ.map (fun ω => c • ω)) (fun n x => c ^ n * K n x) := by
  obtain ⟨M, hm, hk⟩ := h
  refine ⟨fun n => (c : ℂ) ^ n • M n, ?_, fun n => ⟨contDiffOn_const.mul (hk n).1, ?_⟩⟩
  · intro n f
    obtain ⟨hi, t, ht, he⟩ := hm n f
    refine ⟨integrable_prod_fieldLaw_smul c hi, t, ht, ?_⟩
    have hscale : mixedMoment (μ.map (fun ω => c • ω)) f = c ^ n * mixedMoment μ f :=
      mixedMoment_fieldLaw_smul μ c f
    change (c : ℂ) ^ n * M n t = _
    rw [he, hscale, Complex.ofReal_mul, Complex.ofReal_pow]
  · intro f hf hd
    obtain ⟨hi, he⟩ := (hk n).2 f hf hd
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc, smul_apply, smul_eq_mul,
      integral_const_mul, he, and_true]
    exact hi.const_mul _

/-- The selected limit has a positive one-field norm and the full
Schwartz-test cluster property on the same law. -/
theorem Bridge.euclidean {ν : CriticalState} {N : ℕ → ℕ} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} (h : Bridge ν N z μ) : IsEuclideanScalingLimit ν μ :=
  ⟨⟨inverseScale N, z, h.mesh, h.limit⟩, h.centered, os_of_selected h.fourth h.cluster, h.pairing⟩

end IsingI

namespace QFTModel.Ising3D.QuantumFieldTheory

namespace ScalingLimit

/-- A subsequence exists for any prescribed normalization and vanishing mesh. -/
theorem exists_weakly_convergent_subsequence (ν : CriticalState) (p : NormalizationTest)
    (a : ℕ → ℝ) (ha : IsVanishingMesh a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧ IsSubsequentialScalingLimit ν p (a ∘ k) μ :=
  IsingI.exists_weakly_convergent_subsequence ν p a ha

/-- Weak convergence gives mixed moment convergence on the original sequence. -/
theorem mixed_moments_converge (ν : CriticalState) (p : NormalizationTest)
    (a : ℕ → ℝ) (μ : FieldLaw)
    (ht : IsSubsequentialScalingLimit ν p a μ) :
    MixedMomentsConverge ν p a μ ∧ IsVarianceNormalized p μ :=
  IsingI.mixed_moments_converge ν p a μ ht

end ScalingLimit

namespace NonGaussianity

/-- The normalization test itself witnesses failure of a Gaussian marginal. -/
theorem exists_non_gaussian_subsequential_limit (ν : CriticalState) (p : NormalizationTest) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsSubsequentialScalingLimit ν p a μ ∧ HasNonGaussianMarginal μ := by
  obtain ⟨a, μ, ht, _, _, _, hng⟩ := IsingI.exists_normalized_limit ν p
  exact ⟨a, μ, ht, hng⟩

/-- A connected fourth moment survives on pairwise disjoint supports. -/
theorem exists_euclidean_limit_with_separated_connected_moment :
    ∃ (ν : CriticalState) (μ : FieldLaw),
      IsEuclideanScalingLimit ν μ ∧ HasSeparatedConnectedMoment μ := by
  obtain ⟨ν, _, _, μ, h⟩ := IsingI.exists_bridge
  exact ⟨ν, μ, h.euclidean, h.separated⟩

end NonGaussianity

namespace EuclideanField

/-- The common Euclidean limit has a strictly positive reflected pairing. -/
theorem exists_nonzero_euclidean_scaling_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsEuclideanScalingLimit ν μ := by
  obtain ⟨ν, μ, he, _⟩ := NonGaussianity.exists_euclidean_limit_with_separated_connected_moment
  exact ⟨ν, μ, he⟩

/-- The OS moments of the selection-probe limit transform back to the
prescribed law under its positive change of field units. -/
theorem subsequential_limit_has_os_moments (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ)
    (μ : FieldLaw) (hμ : IsSubsequentialScalingLimit ν p a μ) : HasOSMoments μ := by
  obtain ⟨η, c, hc, ht, he⟩ := IsingI.normalized_to_selection hμ
  obtain ⟨N, _, _, hN⟩ := IsingI.selection_real_to_inverse ht
  obtain ⟨E, hs⟩ := (IsingI.euclidean_of_inverseScale (ν := ν) (N := N) hN).2.2.2.1
  rw [he]
  exact ⟨_, IsingI.schwinger_scale hs hc⟩

/-- Smoothness on the separated locus holds for all orders of the given law. -/
theorem subsequential_limit_has_correlation_kernel (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ)
    (μ : FieldLaw) (hμ : IsSubsequentialScalingLimit ν p a μ) :
    ∃ K : CorrelationKernel, RepresentsSeparatedMoments μ K := by
  obtain ⟨η, c, _, ht, he⟩ := IsingI.normalized_to_selection hμ
  obtain ⟨N, _, _, hN⟩ := IsingI.selection_real_to_inverse ht
  rw [he]
  exact ⟨_, IsingI.kernel_scale (IsingI.kernel_of_selection (ν := ν) (N := N) hN) c⟩

/-- A prescribed normalization also permits a positive reflected pairing. -/
theorem exists_positive_reflected_pairing (ν : CriticalState) (p : NormalizationTest) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsSubsequentialScalingLimit ν p a μ ∧ HasPositiveReflectedPairing μ := by
  obtain ⟨a, μ, ht, _, _, hp, _⟩ := IsingI.exists_normalized_limit ν p
  exact ⟨a, μ, ht, hp⟩

end EuclideanField
end QFTModel.Ising3D.QuantumFieldTheory
end
