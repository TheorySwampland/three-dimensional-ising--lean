module

public import UniqueCFT.Observation.Entropy.LogPower
public import UniqueCFT.Observation.Entropy.Sum
public import UniqueCFT.Observation.FiniteDifference.Covariance
public import UniqueCFT.Observation.Likelihood.Truncation
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Global change of input for a finite log truncation. Neither endpoint
density needs an inverse moment on the full observation space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {Γ : Measure Ω} {u v g : Ω → ℝ}
variable {R D U V G : ℝ}

/-- Uniform global comparison under the input law with density g. The
cutoff R can be fixed before taking the microscopic limit. -/
theorem AbsMomentBound.log_change (m : ℕ) (hR : 0 < R)
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hg : IsDensity Γ g)
    (hU : AbsMomentBound Γ (fun x => Real.log (u x)) ((m + 1) * 2 + 2) U)
    (hV : AbsMomentBound Γ (fun x => Real.log (v x)) ((m + 1) * 2 + 2) V)
    (hG : RpowBound Γ g 2 G)
    (hD : L2Bound Γ (fun x => v x - u x) D) :
    AbsMomentBound (densityMeasure Γ g) (fun x => Real.log (v x) - Real.log (u x)) (m + 1)
      (R⁻¹ * (G + ((2 : ℝ) ^ (m + 1)) ^ 2 * (U + V)) + logBoxCost m R * D ^ 2) := by
  let M := (m + 1) * 2 + 2
  let A := ((2 : ℝ) ^ (m + 1)) ^ 2
  have hG₁ : Integrable (fun x => g x ^ 2) Γ := by
    simpa only [Real.rpow_two] using hG.integrable
  have hG₂ : (∫ x, g x ^ 2 ∂Γ) ≤ G := by
    simpa only [Real.rpow_two] using hG.integral_le
  have h₁ : Integrable (fun x => |Real.log (u x)| ^ M + |Real.log (v x)| ^ M) Γ :=
    hU.integrable.add hV.integrable
  have h₂ : Integrable (fun x => g x ^ 2 + A *
      (|Real.log (u x)| ^ M + |Real.log (v x)| ^ M)) Γ :=
    hG₁.add (h₁.const_mul A)
  have h₃ : Integrable (fun x => R⁻¹ * (g x ^ 2 + A *
      (|Real.log (u x)| ^ M + |Real.log (v x)| ^ M)) + logBoxCost m R * (v x - u x) ^ 2) Γ :=
    (h₂.const_mul R⁻¹).add (hD.memLp.integrable_sq.const_mul _)
  have hle : ∀ᵐ x ∂Γ, g x * |Real.log (v x) - Real.log (u x)| ^ (m + 1) ≤
      R⁻¹ * (g x ^ 2 + A * (|Real.log (u x)| ^ M + |Real.log (v x)| ^ M)) +
      logBoxCost m R * (v x - u x) ^ 2 := by
    filter_upwards [hu.positive, hv.positive] with x hx hy using
      weighted_log_power_le m hx hy (g x) hR
  have hm := hV.measurable.sub hU.measurable
  have ha : densityMeasure Γ g ≪ Γ := withDensity_absolutelyContinuous _ _
  have hi := h₃.mono_nonneg
    (hg.integrable.aemeasurable.mul
      ((continuous_abs.measurable.comp_aemeasurable hm).pow_const (m + 1))).aestronglyMeasurable
    (hg.positive.mono fun _ hx => mul_nonneg hx.le (pow_nonneg (abs_nonneg _) _)) hle
  refine ⟨hm.mono_ac ha, (hg.integrable_densityMeasure_iff _).mpr hi, ?_⟩
  rw [hg.integral_densityMeasure, expectation]
  refine (integral_mono_ae hi h₃ hle).trans ?_
  rw [integral_add (h₂.const_mul R⁻¹) (hD.memLp.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hG₁ (h₁.const_mul A),
    integral_const_mul, integral_add hU.integrable hV.integrable]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hG₂
    (mul_le_mul_of_nonneg_left (add_le_add hU.integral_le hV.integral_le) (sq_nonneg _)))
      (inv_nonneg.mpr hR.le))
    (mul_le_mul_of_nonneg_left hD.integral_le (logBoxCost_nonneg m hR.le))

end UniqueCFT.Observation
end
