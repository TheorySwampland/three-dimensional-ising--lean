module

public import UniqueCFT.Model.Reduction
public import UniqueCFT.Conformal.ContinuationTime
public import UniqueCFT.Conformal.Characteristic
public import UniqueCFT.Conformal.Distribution
public import UniqueCFT.Limit.TwoMesh.Fixed

/-! Alternative entry points for establishing the conformal limit.
Analyticity reduces the pointwise calculation to a single open patch in
each higher even degree. A variation of the characteristic functional
instead gives every differentiated moment on the very same limit law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {Δ : ℝ} {K : CorrelationKernel}

/-- Characteristic-functional variation can be checked without having first
chosen smooth representatives of the moments. -/
theorem has_ward_limit_of_characteristic (ht : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hw : CharacteristicTimeWard Δ μ) : HasWardLimit ν p := by
  obtain ⟨K, hk⟩ := exists_kernel (ν := ν) ht
  exact has_ward_limit_of_time ht hs hk ((hw.smeared ht).time_ward_identity hk)

/-- A time-axis Ward identity on a nonempty open patch per higher even
order is equivalent to the full Ward identity on the actual field. -/
theorem has_ward_limit_iff_local (ν : CriticalState) (p : NormalizationTest) :
    HasWardLimit ν p ↔ ∃ (a : ℕ → ℝ) (μ : FieldLaw) (Δ : ℝ) (K : CorrelationKernel),
      IsSubsequentialScalingLimit ν p a μ ∧ IsScaleCovariant μ Δ ∧
      RepresentsSeparatedMoments μ K ∧ HigherEvenLocalTimeWardIdentity Δ K := by
  constructor
  · rintro ⟨a, μ, Δ, K, ht, hs, hk, hw⟩
    exact ⟨a, μ, Δ, K, ht, hs, hk, (conformal_iff_higher_even_local_time_ward
      (ν := ν) ht hs hk).mp (conformal_of_ward (ν := ν) ht hs hk hw)⟩
  · rintro ⟨a, μ, Δ, K, ht, hs, hk, hw⟩
    have hc := (conformal_iff_higher_even_local_time_ward (ν := ν) ht hs hk).mpr hw
    exact ⟨a, μ, Δ, K, ht, hs, hk, ward_of_conformal hc (smooth_kernel hk)⟩

/-- Convergence on the full dyadic sequence together with the scalar
primary law on its limit suffices, with no triadic convergence premise. -/
theorem unique_cft_of_dyadic (h : GeometricLimit ν p 2 μ)
    (hs : IsScaleCovariant μ Δ) (hk : RepresentsSeparatedMoments μ K)
    (hw : HigherEvenLocalTimeWardIdentity Δ K) : HasUniqueCFTLimit ν := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have ht := h.subsequential hb
  have hf := (fixed_iff_scale_covariant (ν := ν) ht).mpr ⟨Δ, hs⟩
  have hc := (conformal_iff_higher_even_local_time_ward (ν := ν) ht hs hk).mpr hw
  exact unique_cft_of_full_conformal (ν := ν) (h.full_of_fixed hb hf) ⟨hs, K, hk, hc⟩

/-- A criterion using only a differential identity on one dyadic field,
in addition to weak convergence and its dilation law. -/
theorem unique_cft_of_dyadic_characteristic (h : GeometricLimit ν p 2 μ)
    (hs : IsScaleCovariant μ Δ) (hw : CharacteristicTimeWard Δ μ) :
    HasUniqueCFTLimit ν := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have ht := h.subsequential hb
  have hf := (fixed_iff_scale_covariant (ν := ν) ht).mpr ⟨Δ, hs⟩
  exact unique_cft_of_ward_limit ((unique_variance_limit_iff_exists_full ν p).mpr
    ⟨μ, h.full_of_fixed hb hf⟩) (has_ward_limit_of_characteristic ht hs hw)

end UniqueCFT
end
