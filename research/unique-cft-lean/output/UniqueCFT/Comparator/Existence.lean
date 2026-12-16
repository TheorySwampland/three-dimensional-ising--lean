module

public import UniqueCFT.Model.Existence

/-! Existence of a conformal quantum field tangent, in the vocabulary
of the two existential questions of the comparator. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

theorem exists_conformal_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw) (Δ : ℝ), IsSubsequentialQFTLimit ν μ ∧ IsConformalField μ Δ := by
  obtain ⟨ν⟩ := UniqueCFT.critical_state_nonempty
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨_,μ,_,Δ,_,hq,_,hc,_⟩ := UniqueCFT.exists_conformal_tangent ν p
  exact ⟨ν,μ,Δ,hq,hc⟩

theorem exists_scale_covariant_qft_limit :
    ∃ (ν : CriticalState) (μ : FieldLaw) (Δ : ℝ), IsSubsequentialQFTLimit ν μ ∧ IsScaleCovariant μ Δ := by
  obtain ⟨ν,μ,Δ,hq,hc⟩ := exists_conformal_qft_limit
  exact ⟨ν,μ,Δ,hq,hc.1⟩

end QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
