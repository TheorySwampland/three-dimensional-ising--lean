module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Exponential decay with a strict margin for the two-dimensional Fourier integral. -/

@[expose] public section

open MeasureTheory

namespace NonzeroQFT.SpectralWedge

/-- Exponentially weighted square integrability in the product norm. -/
def SpectralWedgeL2 (α : ℝ) (f : ℝ × ℝ → ℂ) : Prop :=
  MemLp (fun p => ‖f p‖ * Real.exp (α * ‖p‖)) 2 volume

/-- A linear weight times a strictly decaying exponential is square integrable. -/
theorem memLp_polynomial_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    MemLp (fun p : ℝ × ℝ => Real.exp (-a * ‖p‖) * (1 + ‖p‖)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  let b := 2 * a
  have hb : 0 < b := by positivity
  let C := 120 * Real.exp b / b ^ 5
  have hdecay : Integrable (fun p : ℝ × ℝ => (1 + ‖p‖) ^ (-(3 : ℝ))) volume :=
    integrable_one_add_norm (by norm_num [Module.finrank_prod])
  refine (hdecay.const_mul C).mono' (by fun_prop) (.of_forall fun p => ?_)
  let y := 1 + ‖p‖
  have hy : 0 < y := by positivity
  have hseries : b ^ 5 * y ^ 5 / 120 ≤ Real.exp b * Real.exp (b * ‖p‖) := by
    have h := Real.pow_div_factorial_le_exp (b * y) (by positivity) 5
    rw [mul_pow, show b * y = b + b * ‖p‖ by dsimp [y]; ring, Real.exp_add] at h
    norm_num [Nat.factorial] at h
    exact h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (Real.exp (-a * ‖p‖) * y) ^ 2 ≤ C * y ^ (-(3 : ℝ))
  rw [mul_pow, ← Real.exp_natCast_mul, Real.rpow_neg hy.le, Real.rpow_ofNat]
  rw [show (↑(2 : ℕ) : ℝ) * (-a * ‖p‖) = -(b * ‖p‖) by dsimp [b]; ring,
    Real.exp_neg, mul_comm (Real.exp (b * ‖p‖))⁻¹, ← div_eq_mul_inv, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hy _)).2
  change y ^ 2 * y ^ 3 ≤ (120 * Real.exp b / b ^ 5) * Real.exp (b * ‖p‖)
  rw [← pow_add, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _)]
  simpa only [Nat.reduceAdd, mul_comm, mul_left_comm, mul_assoc] using
    (div_le_iff₀ (show (0 : ℝ) < 120 by norm_num)).1 hseries

/-- A strict margin in the exponential weight gives an integrable majorant
for the Fourier kernel and its first derivatives. -/
theorem spectralWedge_majorant_integrable {α β : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : SpectralWedgeL2 α f) (hβα : β < α) :
    Integrable (fun p => ‖f p‖ * Real.exp (β * ‖p‖) * (1 + ‖p‖)) volume := by
  have h := MemLp.integrable_mul hf (memLp_polynomial_mul_exp_neg (sub_pos.mpr hβα))
  refine h.congr (.of_forall fun p => ?_)
  change (‖f p‖ * Real.exp (α * ‖p‖)) * (Real.exp (-(α - β) * ‖p‖) * (1 + ‖p‖)) = _
  rw [← mul_assoc, mul_assoc ‖f p‖, ← Real.exp_add]
  congr 3
  ring

end NonzeroQFT.SpectralWedge
