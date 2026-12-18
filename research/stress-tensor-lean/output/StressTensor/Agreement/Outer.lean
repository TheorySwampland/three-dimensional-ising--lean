module

public import StressTensor.Agreement.Cut
public import StressTensor.Agreement.Support
import StressTensor.Agreement.Limit

/-! On the exterior of a microscopic cube a uniform L² estimate can
replace a pointwise bound, even with overlapping magnetic windows. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}

/-- The L² hypothesis is only for the weighted exterior table. The
conclusion uses ordinary product volume, independent of the mesh. -/
theorem outer_limit (hK : HasSeparatedLimit ν z ℓ K) (hH : IsTensorTest H)
    (hf : IsCompactFamily f) (ρ : ℝ)
    (hb : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      Integrable (fun p => (cutStep ν z ℓ H f ρ a p) ^ 2) volume ∧
      (∫ p, (cutStep ν z ℓ H f ρ a p) ^ 2) ≤ C) :
    IntegrableOn (integrand K H f) (outside ρ) volume ∧
    Tendsto (fun a => ∫ p, cutStep ν z ℓ H f ρ a p) (𝓝[>] 0)
      (𝓝 (∫ p in outside ρ, integrand K H f p)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨S, hS, hs⟩ := compact_step ν z ℓ hH hf
  have hs' : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p ∉ S, cutStep ν z ℓ H f ρ a p = 0 := by
    filter_upwards [hs] with a ha p hp
    exact Set.indicator_apply_eq_zero.mpr fun _ => ha p hp
  have ht := integral_limit (fun _ ha => integrable_cutStep ν z ℓ ha hH hf ρ)
    (cutStep_tendsto_ae hK hH f ρ) hC hS.measurableSet hS.measure_lt_top.ne hs'
  rwa [integrable_indicator_iff (measurable_outside ρ), integral_indicator
    (measurable_outside ρ)] at ht

/-- If the weighted full table has bounded L² norm, one can omit all
cutoffs. Zero radius is an exact specialization of the exterior proof. -/
theorem weighted_limit (hK : HasSeparatedLimit ν z ℓ K) (hH : IsTensorTest H)
    (hf : IsCompactFamily f)
    (hb : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      Integrable (fun p => (step ν z ℓ H f a p) ^ 2) volume ∧
      (∫ p, (step ν z ℓ H f a p) ^ 2) ≤ C) :
    Integrable (integrand K H f) volume ∧
    Tendsto (fun a => smearedMoment ν z ℓ a H f) (𝓝[>] 0) (𝓝 (∫ p, integrand K H f p)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨S, hS, hs⟩ := compact_step ν z ℓ hH hf
  obtain ⟨hi, ht⟩ := integral_limit (fun _ ha => (integral_step ν z ℓ ha hH hf).1)
    (step_tendsto_ae hK hH f) hC hS.measurableSet hS.measure_lt_top.ne hs
  refine ⟨hi, ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (integral_step ν z ℓ ha hH hf).2

end StressTensor.Agreement
end
