module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import IsingI.Units
import IsingI.LawUnique
import NonGaussianQFT.ProbeRescaling

/-! Compare arbitrary lattice multipliers on one vanishing mesh by measuring
the variance of the same nonnegative test in the two field laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- If two normalizations have nonzero weak limits on the same sequence,
their ratio converges on the original sequence to the positive multiplier
relating those limits. No further subsequence is needed. -/
theorem ratio_of_two_nonzero_limits {ν : CriticalState} {a : ℕ → ℝ} (ha : IsVanishingMesh a)
    {μ η : FieldLaw} {z w : ℝ → NormalizationFactor}
    (hz : IsWeakFieldLimit ν atTop a z μ) (hμ : IsNonzeroLaw μ)
    (hw : IsWeakFieldLimit ν atTop a w η) (hη : IsNonzeroLaw η) :
    ∃ c : NormalizationFactor, Tendsto (fun j => (w (a j) : ℝ) / (z (a j) : ℝ))
      atTop (𝓝 (c : ℝ)) ∧ η = μ.map (fun ω => (c : ℝ) • ω) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨hp, hz'⟩ := IsingI.weak_limit_scale ha hz hμ p
  obtain ⟨hq, hw'⟩ := IsingI.weak_limit_scale ha hw hη p
  let r := fun j => (w (a j) : ℝ) / (z (a j) : ℝ)
  let c : NormalizationFactor := ⟨_, div_pos hq hp⟩
  have hr : Tendsto r atTop (𝓝 (c : ℝ)) := by
    apply Tendsto.congr' _ (hw'.div hz' hp.ne')
    filter_upwards [IsingI.eventually_normalization_pos ν p ha] with j hj
    exact mul_div_mul_right _ _ hj.ne'
  refine ⟨c, hr, ?_⟩
  apply IsingI.law_limit_unique hw.2
  apply Tendsto.congr' _ (ConstructiveQFT.Model.Ising3D.ScalingLimit.tendsto_fieldLaw_smul hz.2 hr)
  filter_upwards [hz.1] with j hj
  apply ProbabilityMeasure.toMeasure_injective
  simp only [rescaledFieldLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable (hj.measurable_smul _)]
  simp only [Function.comp_def, smul_smul, r, div_mul_cancel₀ _ (z (a j)).property.ne']

end UniqueCFT
end
