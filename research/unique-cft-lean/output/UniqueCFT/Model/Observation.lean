module

public import UniqueCFT.Model.Local
public import UniqueCFT.Conformal.ObservationBoundTable

/-! From finite observation estimates for one tangent to the full target.
The proof uses only one probe. The dimension inequalities and the
characteristic-functional calculation are supplied by the preceding layers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {Δ : ℝ}

/-- A single scale-covariant tangent with controlled observations
provides a Ward identity at every order. -/
theorem has_ward_limit_of_observations (ht : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (ho : CosineObservationTables Δ μ) :
    HasWardLimit ν p := by
  obtain ⟨K, hk⟩ := exists_kernel (ν := ν) ht
  exact ⟨a, μ, Δ, K, ht, hs, hk, ward_of_conformal (ho.conformal ht hs hk) (smooth_kernel hk)⟩

/-- The finite observation estimate only needs to be checked on the
common limit. Its exponent is obtained from the ratios on the lattice. -/
theorem unique_cft_of_full_observations (hl : IsFullScalingLimit ν p μ)
    (ho : ∀ Δ : ℝ, HasScalingExponent ν p Δ → IsScaleCovariant μ Δ →
      CosineObservationTables Δ μ) :
    HasUniqueCFTLimit ν := by
  obtain ⟨Δ, hΔ, hs⟩ := scaling_limit_has_dimension ν p μ hl
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht := hl.isSubsequentialScalingLimit (a := a) ⟨hp, hz⟩
  exact unique_cft_of_ward_limit ((unique_variance_limit_iff_exists_full ν p).mpr ⟨μ, hl⟩)
    (has_ward_limit_of_observations ht hs (ho Δ hΔ hs))

end UniqueCFT
end
