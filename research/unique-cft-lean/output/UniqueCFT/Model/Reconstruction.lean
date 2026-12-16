module

public import UniqueCFT.Model.Interface
public import UniqueCFT.Limit.Unit
public import UniqueCFT.Limit.Classification
import IsingI.Every
import IsingI.Critical

/-! Ising I supplies non-Gaussianity and reconstruction on a prescribed
weak limit. The full limit keeps that law, including its field units. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {Δ : ℝ}

/-- The quantification over critical free states has a lattice witness. -/
theorem critical_state_nonempty : Nonempty CriticalState := by
  obtain ⟨ν, hν, _⟩ := IsingI.exists_unique_critical_free_state
  exact ⟨ν, hν⟩

/-- Apply Ising I to the specified weak limit without changing the law or its units. -/
theorem non_gaussian_of_weak_limit {a : ℕ → ℝ} (ha : IsVanishingMesh a)
    (hw : IsWeakFieldLimit ν atTop a z μ) (hn : IsNonzeroLaw μ) :
    ∃ R : WightmanFamily 2, IsNonGaussianQuantumField μ R := by
  obtain ⟨R, h⟩ := IsingI.every_subsequential_limit_is_non_gaussian_qft ν a z μ ha hw hn
  exact ⟨R, h.nonzero, h.centered, h.reconstruction, h.marginal, h.negative, h.truncated⟩

/-- A unit two-point coefficient excludes a law concentrated on the zero field. -/
theorem nonzero_of_unit_two_point (hc : IsNormalizedConformalField μ Δ) : IsNonzeroLaw μ := by
  intro hz
  have he : μ = μ.map (fun ω => (2 : ℝ) • ω) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hz, Measure.map_dirac' (continuous_const_smul _).measurable]
    simp
  have h := hc.multiplier_eq_one hc (by norm_num : (0 : ℝ) < 2) he
  norm_num at h

/-- A full weak limit in the two-point convention already includes all the
ingredients required to reconstruct and classify the unique theory. -/
theorem unique_cft_of_normalized_field (hw : IsWeakFieldLimit ν (𝓝[>] 0) id z μ)
    (hc : IsNormalizedConformalField μ Δ) : HasUniqueCFTLimit ν := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ha : IsVanishingMesh a := ⟨hp, hz⟩
  have hn := nonzero_of_unit_two_point hc
  obtain ⟨R, hR⟩ := non_gaussian_of_weak_limit ha (weak_limit_along_mesh hw ha) hn
  exact ⟨z, μ, R, Δ, full_field_limit_of_weak hw hn, hR, hc,
    classifies_of_weak_limit hw hR.reconstruction hc.1⟩

/-- The Ising-specific reduction preserves the field law and the dimension. -/
theorem unique_cft_iff_normalized_field (ν : CriticalState) :
    HasUniqueCFTLimit ν ↔ ∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (Δ : ℝ),
      IsWeakFieldLimit ν (𝓝[>] 0) id z μ ∧ IsNormalizedConformalField μ Δ := by
  constructor
  · rintro ⟨z, μ, _, Δ, hl, _, hc, _⟩
    exact ⟨z, μ, Δ, hl.1, hc⟩
  · rintro ⟨_, _, _, hw, hc⟩
    exact unique_cft_of_normalized_field hw hc

/-- Every nonzero weak limit in any units is conformal and has a non-Gaussian
reconstruction with the same scaling dimension as the full limit. -/
theorem HasUniqueCFTLimit.every_limit (h : HasUniqueCFTLimit ν) :
    ∃ Δ : ℝ, ∀ η : FieldLaw, IsWeakSubsequentialLimit ν η → IsNonzeroLaw η →
      IsConformalField η Δ ∧ ∃ T : WightmanFamily 2, IsNonGaussianQuantumField η T := by
  obtain ⟨_, _, _, Δ, _, _, hc, hu⟩ := h
  refine ⟨Δ, fun η hw hn => ⟨hu.is_conformal_field hc hw hn, ?_⟩⟩
  obtain ⟨_, _, ha, ht⟩ := hw
  exact non_gaussian_of_weak_limit ha ht hn

end UniqueCFT
end
