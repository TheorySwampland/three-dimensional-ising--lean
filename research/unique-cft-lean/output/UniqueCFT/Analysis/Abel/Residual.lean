module

public import UniqueCFT.Analysis.Abel.Double
public import UniqueCFT.Analysis.Abel.Scaling
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Subtract the affine solution in the reciprocal variable. The second
Abel transform forces the apparent pole to vanish by absolute integrability,
and the remaining weighted error has vanishing primitive. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Abel

open MeasureTheory Set Real

variable {t₀ a b c s S : ℝ} {l : ℝ → ℝ}

/-- Weighted difference from the predicted affine profile. -/
def residual (l : ℝ → ℝ) (b c v : ℝ) : ℝ := (l (1 / v) - (b + 2 * c * v)) * kernel v

theorem residual_convolution
    (h : ∀ t > t₀, HasAverage l t (a * t + b + c / t))
    (hs : 0 < s) (ht : t₀ < 1 / s) :
    IntegrableOn (fun v => residual l b c v * kernel (s - v)) (Ioo 0 s) ∧
    (∫ v in Ioo 0 s, residual l b c v * kernel (s - v)) = (π * a) * s⁻¹ := by
  obtain ⟨hi, he⟩ := (h _ ht).rescale hs
  obtain ⟨hi', he'⟩ := affine_convolution hs b c
  simp only [residual, sub_mul]
  refine ⟨hi.sub hi', ?_⟩
  rw [integral_sub hi hi', he, he']
  field_simp
  ring

/-- A pole on a nonempty interval is integrable only for zero residue. -/
theorem pole_zero (hs : 0 < s)
    (hi : IntegrableOn (fun u : ℝ => a * u⁻¹) (Ioo 0 s)) : a = 0 := by
  by_contra ha
  have h : IntegrableOn (fun u : ℝ => u ^ (-1 : ℝ)) (Ioo 0 s) := by
    simp only [rpow_neg_one]
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr ha) _).mp hi
  exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff hs).mp h)

/-- One finite interval in reciprocal distance suffices to kill the pole.
The zero-primitive conclusion holds on every such interval. -/
theorem residual_primitive (h : ∀ t > t₀, HasAverage l t (a * t + b + c / t))
    (hS : 0 < S) (ht : t₀ < 1 / S) :
    a = 0 ∧ IntegrableOn (residual l b c) (Ioo 0 S) ∧
      (∫ v in Ioo 0 S, residual l b c v) = 0 := by
  have hi := drop_endpoint_weight (residual_convolution h hS ht).1
  obtain ⟨hG, hE⟩ := double_abel (G := fun s => (π * a) * s⁻¹) hi
    (fun _ hs => (residual_convolution h hs.1
      (ht.trans_le (one_div_le_one_div_of_le hs.1 hs.2.le))).2)
  have ha := (mul_eq_zero.mp (pole_zero hS (drop_endpoint_weight hG))).resolve_left pi_ne_zero
  refine ⟨ha, hi, ?_⟩
  rw [ha] at hE
  simp only [mul_zero, zero_mul, integral_zero] at hE
  exact (mul_eq_zero.mp hE.symm).resolve_right pi_ne_zero

end UniqueCFT.Abel
end
