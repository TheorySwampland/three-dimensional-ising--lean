module

public import UniqueCFT.Field.TwoPoint
public import UniqueCFT.Field.Similarity
import IsingI.Every
import IsingI.Units

/-! The dilation law suffices for the two-point normalization, even in
arbitrary positive lattice units. -/

@[expose] public section
namespace UniqueCFT

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

variable {ν : CriticalState} {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ}

/-- The variance-normalized limit needs only the joint dilation law. -/
theorem exists_unit_two_point_of_scale {p : NormalizationTest} {a : ℕ → ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) :
    ∃ c : ℝ, 0 < c ∧ HasUnitTwoPointFunction Δ (fun n x => c ^ n * K n x) :=
  exists_unit_two_point_of_similarity hμ hK (similarity_covariant hμ hs hK)

/-- Griffiths positivity for every nonzero weak limit in arbitrary positive units. -/
theorem mixed_moment_nonneg_of_weak_limit (hμ : IsWeakSubsequentialLimit ν μ)
    (hne : IsNonzeroLaw μ) {n : ℕ} (f : Fin n → RealTest) (hf : ∀ i x, 0 ≤ f i x) :
    0 ≤ mixedMoment μ f := by
  obtain ⟨a, z, ha, hw⟩ := hμ
  obtain ⟨_, η, c, hc, ht, he⟩ := IsingI.reduce_units ha hw hne
  rw [he, mixedMoment_rescale]
  exact mul_nonneg (pow_nonneg hc.le n) (mixed_moment_nonneg ht f hf)

/-- A scale-covariant nonzero weak limit from arbitrary lattice units
admits a positive change of units fixing every separated two-point value. -/
theorem exists_unit_two_point_of_weak_limit (hμ : IsWeakSubsequentialLimit ν μ)
    (hne : IsNonzeroLaw μ) (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    ∃ c : ℝ, 0 < c ∧ HasUnitTwoPointFunction Δ (fun n x => c ^ n * K n x) := by
  have h₄ := mixed_moment_nonneg_of_weak_limit hμ hne (n := 4)
  obtain ⟨a, z, ha, hw⟩ := hμ
  obtain ⟨R, hR⟩ := IsingI.every_subsequential_limit_is_non_gaussian_qft ν a z μ ha hw hne
  obtain ⟨_, E, hE, _⟩ := hR.reconstruction
  have hsim := similarity_covariant_of_os ⟨E, hE⟩ hs hK
  exact hsim.exists_unit_two_point (exists_positive_two_point_of_fourth_sign hK hR.negative h₄)

end UniqueCFT
