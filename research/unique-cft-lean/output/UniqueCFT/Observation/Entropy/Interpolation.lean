module

public import UniqueCFT.Observation.Entropy.Moment
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Interpolation between two nonnegative integrable functions and
lowering the order of real moments on a probability space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {Γ : Measure Ω}
variable {f g : Ω → ℝ} {a b p q K : ℝ}

private theorem memLp_fractional_power (hf : Integrable f Γ)
    (hf₀ : ∀ᵐ x ∂Γ, 0 ≤ f x) (ha : 0 < a) :
    MemLp (fun x => f x ^ a) (ENNReal.ofReal a⁻¹) Γ := by
  have hp := inv_pos.mpr ha
  rw [← integrable_norm_rpow_iff (hf.aemeasurable.pow_const a).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  refine hf.congr ?_
  filter_upwards [hf₀] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _), Real.rpow_rpow_inv hx ha.ne']

private theorem integral_fractional_power (hf₀ : ∀ᵐ x ∂Γ, 0 ≤ f x) (ha : 0 < a) :
    (∫ x, (f x ^ a) ^ a⁻¹ ∂Γ) = ∫ x, f x ∂Γ := by
  refine integral_congr_ae ?_
  filter_upwards [hf₀] with x hx using Real.rpow_rpow_inv hx ha.ne'

/-- Hölder interpolation, including integrability of the interpolant.
The two factors need not be positive almost everywhere. -/
theorem integral_geometric_mean (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hf : Integrable f Γ) (hg : Integrable g Γ)
    (hf₀ : ∀ᵐ x ∂Γ, 0 ≤ f x) (hg₀ : ∀ᵐ x ∂Γ, 0 ≤ g x) :
    Integrable (fun x => f x ^ a * g x ^ b) Γ ∧
    (∫ x, f x ^ a * g x ^ b ∂Γ) ≤ (∫ x, f x ∂Γ) ^ a * (∫ x, g x ∂Γ) ^ b := by
  have hpq := Real.HolderConjugate.inv_inv ha hb hab
  have hf' := memLp_fractional_power hf hf₀ ha
  have hg' := memLp_fractional_power hg hg₀ hb
  have := hpq.ennrealOfReal
  refine ⟨hf'.integrable_mul hg', ?_⟩
  have hm := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (hf₀.mono fun x hx => Real.rpow_nonneg hx a) (hg₀.mono fun x hx => Real.rpow_nonneg hx b)
    hf' hg'
  simpa only [integral_fractional_power hf₀ ha, integral_fractional_power hg₀ hb,
    one_div, inv_inv] using hm

/-- Reducing the magnitude of a positive or negative moment exponent
costs at most the mass of the reference probability. -/
theorem RpowBound.weaken_exponent [IsProbabilityMeasure Γ]
    (h : RpowBound Γ f p K) (hm : AEMeasurable f Γ) (hf : ∀ᵐ x ∂Γ, 0 < f x)
    (hq : (0 ≤ q ∧ q ≤ p) ∨ (p ≤ q ∧ q ≤ 0)) :
    RpowBound Γ f q (1 + K) := by
  have hi := (integrable_const (μ := Γ) (1 : ℝ)).add h.integrable
  have hle : ∀ᵐ x ∂Γ, f x ^ q ≤ 1 + f x ^ p := by
    filter_upwards [hf] with x hx
    have h₁ := Real.rpow_nonneg hx.le p
    rcases hq with hq | hq <;> rcases le_total (f x) 1 with hh | hh
    · exact (Real.rpow_le_one hx.le hh hq.1).trans (le_add_of_nonneg_right h₁)
    · exact (Real.rpow_le_rpow_of_exponent_le hh hq.2).trans
        (le_add_of_nonneg_left zero_le_one)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hh hq.1).trans
        (le_add_of_nonneg_left zero_le_one)
    · exact (Real.rpow_le_rpow_of_exponent_le hh hq.2).trans
        (by simpa only [Real.rpow_zero] using le_add_of_nonneg_right (a := (1 : ℝ)) h₁)
  have hj := hi.mono_nonneg (hm.pow_const q).aestronglyMeasurable
    (hf.mono fun x hx => Real.rpow_nonneg hx.le q) hle
  refine ⟨hj, (integral_mono_ae hj hi hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) h.integrable, integral_const, probReal_univ, one_smul]
  exact add_le_add_right h.integral_le 1

end UniqueCFT.Observation
end
