module

public import StressTensor.Mirror.Prediction
public import StressTensor.Mirror.ShellRatio

/-! The shell estimates required by the overlap argument follow either
from a one-sided bound in lattice units or from the calibrated asymptotic
ratio. Limits are over all positive real radii, with no rate assumption. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter QFTModel.Ising3D UniqueCFT.Mixing
open StressTensor.Contact
open scoped Topology

variable {ν : CriticalState} {S : Finset Site} {Z : SpinConfiguration → ℝ}
    {L : ℝ → ℝ} {l C c : ℝ}

theorem bounded_of_scale (hZ : SpinLocal S Z)
    (hL : Tendsto L atTop (𝓝 l))
    (h : ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν hZ t‖ ≤ C * L t) :
    ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν hZ t‖ ≤ C * l + 1 := by
  filter_upwards [h, (hL.const_mul C).eventually_le_const (lt_add_one _)] with t ht ht'
  exact ht.trans ht'

/-- The fixed-template normalization identity, including eventual
nonvanishing of the microscopic denominator. -/
theorem amplitude_of_ratio (hZ : SpinLocal S Z)
    (hL : Tendsto L atTop (𝓝 l)) (hc : 0 < c)
    (h : Tendsto (fun t : ℝ => L t / (t ^ 3 * ‖forecast ν hZ t‖)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => t ^ 3 * ‖forecast ν hZ t‖) atTop (𝓝 (l / c)) := by
  refine (hL.div h hc.ne').congr' ?_
  filter_upwards [h.eventually_ne hc.ne'] with t ht
  have hn : L t ≠ 0 := fun he => ht (by rw [he, zero_div])
  rw [Pi.div_apply, div_div_eq_mul_div, mul_div_cancel_left₀ _ hn]

theorem decay_of_scale (hZ : SpinLocal (box 1) Z) (hL : Tendsto L atTop (𝓝 l))
    (h : ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν hZ t‖ ≤ C * L t) :
    CubicDecay ν Z :=
  cubic_decay_of_Q hZ (bounded_of_scale hZ hL h)

theorem decay_of_ratio (hZ : SpinLocal (box 1) Z)
    (hL : Tendsto L atTop (𝓝 l)) (hc : 0 < c)
    (h : Tendsto (fun t : ℝ => L t / (t ^ 3 * ‖forecast ν hZ t‖)) atTop (𝓝 c)) :
    CubicDecay ν Z :=
  cubic_decay_of_Q hZ ((amplitude_of_ratio hZ hL hc h).eventually_le_const (lt_add_one _))

theorem prediction_of_scales (ℓ : ℝ × ℝ) {D F : ℝ → ℝ} {d f B₁ B₂ : ℝ}
    (hd : Tendsto D atTop (𝓝 d)) (hf : Tendsto F atTop (𝓝 f))
    (h₁ : ∀ᶠ t : ℝ in atTop, t ^ 3 *
      ‖forecast ν ((bond_local 0).sub (bond_local 1)) t‖ ≤ B₁ * D t)
    (h₂ : ∀ᶠ t : ℝ in atTop, t ^ 3 *
      ‖forecast ν (average_local 0 1 (by decide)) t‖ ≤ B₂ * F t) :
    PredictionBound ν ℓ :=
  prediction_of_channels ℓ (decay_of_scale _ hd h₁) (decay_of_scale _ hf h₂)

theorem prediction_of_ratios (ℓ : ℝ × ℝ) {D F : ℝ → ℝ} {d f u v : ℝ}
    (hd : Tendsto D atTop (𝓝 d)) (hf : Tendsto F atTop (𝓝 f))
    (hu : 0 < u) (hv : 0 < v)
    (h₁ : Tendsto (fun t : ℝ => D t / (t ^ 3 *
      ‖forecast ν ((bond_local 0).sub (bond_local 1)) t‖)) atTop (𝓝 u))
    (h₂ : Tendsto (fun t : ℝ => F t / (t ^ 3 *
      ‖forecast ν (average_local 0 1 (by decide)) t‖)) atTop (𝓝 v)) :
    PredictionBound ν ℓ :=
  prediction_of_channels ℓ (decay_of_ratio _ hd hu h₁) (decay_of_ratio _ hf hv h₂)

end StressTensor.Mirror
end
