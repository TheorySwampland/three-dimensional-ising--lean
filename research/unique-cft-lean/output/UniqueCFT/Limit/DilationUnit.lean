module

public import UniqueCFT.Limit.Dilation
import UniqueCFT.Field.Scale

/-! The dimension in arbitrary positive lattice units. Ratios of lattice
multipliers have the reciprocal power law even when the multipliers include
a slowly varying factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}

/-- In the original units the ratio has exponent minus the field dimension.
Only the asymptotic product of the multiplier and one probe norm is needed. -/
theorem full_multiplier_ratio (h : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    {p : NormalizationTest} {Δ : ℝ} (hΔ : HasScalingExponent ν p Δ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a => (z (r * a) : ℝ) / (z a : ℝ)) (𝓝[>] 0) (𝓝 (r ^ (-Δ))) := by
  obtain ⟨hc, ht⟩ := full_weak_limit_scale h hn p
  have hd := (Real.rpow_pos_of_pos hr Δ).ne'
  have hlim := ((ht.comp (tendsto_pos_mul_zero hr)).div ht hc.ne').div (hΔ r hr) hd
  apply Tendsto.congr' _ (show Tendsto _ _ (𝓝 (r ^ (-Δ))) by
    simpa only [div_self hc.ne', one_div, Real.rpow_neg hr.le] using hlim)
  filter_upwards [(hΔ r hr).eventually_ne hd] with a ha
  simp only [Pi.div_apply, Function.comp_apply, mul_div_mul_comm, mul_div_cancel_right₀ _ ha]

/-- Existence of a nonzero full weak limit in general positive units
fixes the dimension of that very law. The exponent is the same for every
variance probe and changes sign for the lattice multiplier. -/
theorem full_weak_limit_has_dimension (h : IsWeakFieldLimit ν (𝓝[>] 0) id z μ)
    (hn : IsNonzeroLaw μ) :
    ∃ Δ : ℝ, IsScaleCovariant μ Δ ∧ (∀ p : NormalizationTest, HasScalingExponent ν p Δ) ∧
      ∀ r : ℝ, 0 < r → Tendsto (fun a => (z (r * a) : ℝ) / (z a : ℝ))
        (𝓝[>] 0) (𝓝 (r ^ (-Δ))) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨c, hc, hl⟩ := exists_full_scaling_limit_of_weak h hn p
  obtain ⟨Δ, hΔ, hs⟩ := scaling_limit_has_dimension ν p _ hl
  refine ⟨Δ, ?_, scaling_exponent_change_test (ν := ν) hl hΔ,
    fun _ hr => full_multiplier_ratio h hn hΔ hr⟩
  have hu : (μ.map (fun ω => c • ω)).map (fun ω => c⁻¹ • ω) = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
    simp only [Function.comp_def, inv_smul_smul₀ hc.ne']
    exact Measure.map_id
  exact hu ▸ scale_covariant_rescale hs c⁻¹

end UniqueCFT
end

