module

public import UniqueCFT.Model.Selection
public import UniqueCFT.Lattice.TwoPoint.Full
public import UniqueCFT.Selection.LandingCountable
import IsingI.Variance
import IsingI.Units

/-!
# Equality states before uniqueness

A cofinal upper bound produces an actual critical tangent at small
derivative. Its fixedness suffices for scale covariance of a non-Gaussian
quantum field. No endpoint comparison or rigidity is needed for this step.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Selection
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ}

/-- Reconstruction on the selected sequence with the original field law. -/
theorem tangent_quantum_field (ht : IsSubsequentialScalingLimit ν p a μ) :
    IsSubsequentialQFTLimit ν μ ∧ ∃ R : WightmanFamily 2, IsNonGaussianQuantumField μ R := by
  obtain ⟨hn, z, hw⟩ := IsingI.variance_as_weak_limit (ν := ν) ht
  obtain ⟨R, hR⟩ := non_gaussian_of_weak_limit ht.1 hw hn
  exact ⟨⟨⟨a, z, ht.1, (IsingI.reduce_units ht.1 hw hn).1⟩,
    hR.centered, R, hR.reconstruction⟩, R, hR⟩

/-- The equality set contains a law reached by a real sequence of spacings. -/
theorem equality_tangent (ν : CriticalState) (p : NormalizationTest)
    (hc : PotentialControl M T L e)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k))) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsSubsequentialScalingLimit ν p a μ ∧
      lawProfile μ ∈ equalitySet (magneticOrbit ν p) M T := by
  obtain ⟨x, hx⟩ := hc.equalitySet_nonempty (magneticOrbit_compactTail ν p) hb
  obtain ⟨a, μ, ht, rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (equalitySet_subset_clusterSet hx)
  exact ⟨a, μ, ht, hx⟩

/-- A tangent fixed at two scales gives a common scaling dimension for its
law and its two-point kernel, strictly inside the Ising interval. -/
theorem FixedOn.dimension {G : Set LawProfile} (hf : FixedOn p G)
    (ht : IsSubsequentialScalingLimit ν p a μ) (hx : lawProfile μ ∈ G) :
    ∃ Δ : ℝ, IsScaleCovariant μ Δ ∧ 1/2 < Δ ∧ Δ < 3/4 := by
  have hu := (fixed_iff_two_three (ν := ν) ht).mpr (hf μ hx)
  obtain ⟨Δ, hs⟩ := (fixed_iff_scale_covariant (ν := ν) ht).mp hu
  obtain ⟨K, hK⟩ := exists_kernel (ν := ν) ht
  exact ⟨Δ, hs, TwoPoint.strict_dimension_bounds ht hs hK⟩

/-- A scale-covariant QFT already exists before any no-drift argument. -/
theorem scale_tangent_of_potential (hc : PotentialControl M T L e)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hf : FixedOn p (equalitySet (magneticOrbit ν p) M T)) :
    ∃ (μ : FieldLaw) (Δ : ℝ), IsSubsequentialQFTLimit ν μ ∧
      IsScaleCovariant μ Δ ∧ 1/2 < Δ ∧ Δ < 3/4 ∧
      lawProfile μ ∈ equalitySet (magneticOrbit ν p) M T := by
  obtain ⟨a, μ, ht, hx⟩ := equality_tangent ν p hc hb
  obtain ⟨Δ, hs, hlo, hhi⟩ := hf.dimension ht hx
  exact ⟨μ, Δ, (tangent_quantum_field ht).1, hs, hlo, hhi, hx⟩

/-- If equality states are countable, comparison of quiet readings
at a common endpoint suffices without a local rigidity estimate. -/
theorem full_limit_of_countable_equality (hc : PotentialControl M T L e)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hf : FixedOn p (equalitySet (magneticOrbit ν p) M T))
    (hd : EndpointDifference (magneticOrbit ν p) M T L)
    (hn : (equalitySet (magneticOrbit ν p) M T).Countable) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ ∧
      lawProfile μ ∈ equalitySet (magneticOrbit ν p) M T := by
  have hs := hf.stable (ν := ν) equalitySet_subset_clusterSet
  obtain ⟨x, hx, hlim⟩ := hc.tendsto_of_countable_difference
    (magneticOrbit_compactTail ν p) hb hs hd hn
  obtain ⟨a, μ, _, rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp (equalitySet_subset_clusterSet hx)
  exact ⟨μ, isFullScalingLimit_iff_magneticOrbit.mpr hlim, hx⟩

end UniqueCFT
end
