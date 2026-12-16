module

public import UniqueCFT.Model.Tangent
public import UniqueCFT.Conformal.ConverseTransfer
public import UniqueCFT.Conformal.LowOrderOrdered
public import UniqueCFT.Limit.TwoMesh
import IsingI.Variance

/-! Exact criteria for the unique CFT. The Ward tangent may be selected
separately from the proof of convergence on the full mesh. All comparisons
are at one fixed but arbitrary variance probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {Δ : ℝ} {K : CorrelationKernel}

/-- A full variance limit and its separated conformal kernels suffice.
The positive multiplier is determined in the continuum. -/
theorem unique_cft_of_full_conformal (hl : IsFullScalingLimit ν p μ)
    (hc : IsConformalField μ Δ) : HasUniqueCFTLimit ν := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht := hl.isSubsequentialScalingLimit (a := a) ⟨hp, hz⟩
  obtain ⟨hs, K, hK, hcov⟩ := hc
  obtain ⟨c, hpos, hu⟩ := exists_unit_two_point (ν := ν) ht hK hcov
  obtain ⟨z, hlim, _⟩ := exists_rescaled_field_limit (ν := ν) hl hpos
  exact unique_cft_of_normalized_field hlim.1
    ⟨scale_covariant_rescale hs c, _, hK.rescale c, conformal_covariant_rescale hcov c, hu⟩

/-- The law in the Ward identity is the law of the full limit by uniqueness.
This also fixes the dimension at which the identity is used. -/
theorem unique_cft_of_ward_limit (hu : UniqueVarianceLimit ν p)
    (hw : HasWardLimit ν p) : HasUniqueCFTLimit ν := by
  obtain ⟨μ, hl⟩ := hu.exists_full
  obtain ⟨a, η, Δ, K, ht, hs, hk, he⟩ := hw
  obtain rfl := eq_of_full_scaling_limit (ν := ν) hl ht
  exact unique_cft_of_full_conformal (ν := ν) hl
    ⟨hs, K, hk, conformal_of_ward (ν := ν) ht hs hk he⟩

/-- Every variance probe recovers a Ward tangent from the full classification. -/
theorem HasUniqueCFTLimit.ward_limit (h : HasUniqueCFTLimit ν) (p : NormalizationTest) :
    HasWardLimit ν p := by
  obtain ⟨μ, hl⟩ := (h.unique_variance p).exists_full
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht := hl.isSubsequentialScalingLimit (a := a) ⟨hp, hz⟩
  obtain ⟨Δ, hc⟩ := h.conformal_tangent ht
  obtain ⟨K, hk⟩ := exists_kernel (ν := ν) ht
  exact ⟨a, μ, Δ, K, ht, hc.1, hk, ward_of_field hc hk⟩

/-- The whole target is equivalent to two statements at a single probe. -/
theorem unique_cft_iff_uniqueness_and_ward (ν : CriticalState) (p : NormalizationTest) :
    HasUniqueCFTLimit ν ↔ UniqueVarianceLimit ν p ∧ HasWardLimit ν p :=
  ⟨fun h => ⟨h.unique_variance p, h.ward_limit p⟩, fun h => unique_cft_of_ward_limit h.1 h.2⟩

/-- It even suffices to test a single ordered time chamber in higher even degrees. -/
theorem has_ward_limit_iff_higher_even (ν : CriticalState) (p : NormalizationTest) :
    HasWardLimit ν p ↔ ∃ (a : ℕ → ℝ) (μ : FieldLaw) (Δ : ℝ) (K : CorrelationKernel),
      IsSubsequentialScalingLimit ν p a μ ∧ IsScaleCovariant μ Δ ∧
      RepresentsSeparatedMoments μ K ∧ HigherEvenOrderedTimeWardIdentity Δ K := by
  constructor
  · rintro ⟨a, μ, Δ, K, ht, hs, hk, hw⟩
    exact ⟨a, μ, Δ, K, ht, hs, hk, (conformal_iff_higher_even_ordered_time_ward
      (ν := ν) ht hs hk).mp (conformal_of_ward (ν := ν) ht hs hk hw)⟩
  · rintro ⟨a, μ, Δ, K, ht, hs, hk, hw⟩
    exact has_ward_limit_of_time ht hs hk (hw.time_ward_identity ht hs hk)

/-- A discrete convergence criterion coupled to one continuum identity.
The dyadic and triadic laws may initially be different. -/
theorem unique_cft_iff_two_meshes_and_ward (ν : CriticalState) (p : NormalizationTest) :
    HasUniqueCFTLimit ν ↔ TwoMeshLimit ν p 2 3 ∧ HasWardLimit ν p := by
  rw [unique_cft_iff_uniqueness_and_ward ν p, unique_variance_limit_iff_unique_full_limit,
    two_meshes_iff_unique_full_limit]

/-- The scalar Ward identity on the actual field is necessary as well as
sufficient once the full variance limit is known. -/
theorem unique_cft_iff_ward_of_full (hl : IsFullScalingLimit ν p μ)
    (hs : IsScaleCovariant μ Δ) (hk : RepresentsSeparatedMoments μ K) :
    HasUniqueCFTLimit ν ↔ WardIdentity Δ K := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht := hl.isSubsequentialScalingLimit (a := a) ⟨hp, hz⟩
  constructor
  · intro h
    obtain ⟨hn, z, hm⟩ := IsingI.variance_as_weak_limit (ν := ν) ht
    obtain ⟨δ, hall⟩ := h.every_limit
    obtain ⟨hc, _, hq⟩ := hall μ ⟨a, z, ht.1, hm⟩ hn
    obtain rfl := scale_dimension_unique hq.reconstruction.1 hc.1 hs
    exact ward_of_field hc hk
  · intro hw
    exact unique_cft_of_full_conformal (ν := ν) hl
      ⟨hs, K, hk, conformal_of_ward (ν := ν) ht hs hk hw⟩

end UniqueCFT
end
