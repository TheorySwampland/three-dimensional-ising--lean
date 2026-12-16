module

public import UniqueCFT.Conformal.Pressure.Approximation.Transport
public import UniqueCFT.Conformal.Pressure.Average.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalization preserves strict positivity of the norm and controls
the energy of a vector-state approximation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Approximation

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : TubeAxis H} {U : Flow (Motion H)} {M N : VonNeumannAlgebra H}
    {Ω ξ : H} {K s r : ℝ}

def rescale (x : H) : H := ‖x‖⁻¹ • x

omit [CompleteSpace H] in
theorem rescale_norm (hx : 1 / 2 < ‖ξ‖) : ‖rescale ξ‖ = 1 := by
  rw [rescale, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (by linarith only [hx])

theorem Dominated.rescale (d : Dominated M Ω ξ K) (hx : 1 / 2 < ‖ξ‖)
    (hk : 0 ≤ K) : Dominated M Ω (Approximation.rescale ξ) (2*K) := by
  have he : ‖‖ξ‖⁻¹‖ ≤ 2 := by
    rw [norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (inv_le_iff_one_le_mul₀ (show 0 < ‖ξ‖ by linarith only [hx])).mpr
      (by linarith only [hx])
  intro X hX
  exact ((d.smul _ ) X hX).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hk) (norm_nonneg _))

omit [CompleteSpace H] in
theorem rescale_limit {v : ℕ → H} (hx : ‖ξ‖ = 1) (hv : Tendsto v atTop (𝓝 ξ)) :
    Tendsto (fun n => rescale (v n)) atTop (𝓝 ξ) := by
  have he := hv.norm
  rw [hx] at he
  simpa only [rescale, inv_one, one_smul] using (he.inv₀ one_ne_zero).smul hv

variable (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
include h

omit [CompleteSpace H] in
theorem cost_rescale (x : H) :
    cost A (rescale x) = ENNReal.ofReal (‖x‖⁻¹ ^ 2) * cost A x := by
  apply tendsto_nhds_unique_of_eventuallyEq (rate_tendsto h (rescale x))
    (ENNReal.Tendsto.const_mul (rate_tendsto h x) (Or.inr ENNReal.ofReal_ne_top))
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hw : 0 ≤ u/2 := div_nonneg (show 0 < u from hu).le zero_le_two
  have hl (y : H) : loss A y u = ‖y‖^2 - ‖heat A (u/2) y‖^2 := by
    simpa only [add_halves] using loss_double h y hw
  have he : heat A (u/2) (rescale x) = ‖x‖⁻¹ • heat A (u/2) x :=
    ((heat A (u/2)).restrictScalars ℝ).map_smul _ _
  rw [rate, rate, ← ENNReal.ofReal_mul (sq_nonneg _), hl, hl, he, rescale, norm_smul,
      norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  congr 1
  ring

omit [CompleteSpace H] in
theorem cost_rescale_limit {v : ℕ → H} (hx : ‖ξ‖ = 1) (hv : Tendsto v atTop (𝓝 ξ))
    (hc : Tendsto (fun n => cost A (v n)) atTop (𝓝 (cost A ξ))) :
    Tendsto (fun n => cost A (rescale (v n))) atTop (𝓝 (cost A ξ)) := by
  have he := hv.norm
  rw [hx] at he
  have hh := ENNReal.tendsto_ofReal ((he.inv₀ one_ne_zero).pow 2)
  rw [inv_one, one_pow, ENNReal.ofReal_one] at hh
  simp_rw [cost_rescale h]
  simpa only [one_mul] using ENNReal.Tendsto.mul hh (Or.inl one_ne_zero) hc
    (Or.inr ENNReal.one_ne_top)

end UniqueCFT.Entropy.Pressure.Approximation
end
