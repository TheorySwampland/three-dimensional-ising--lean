module

public import UniqueCFT.Selection.Inner.Polygon.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the chosen polygon order the tip cost gains v⁴, and outside
the tips the inverse power weight grows by at most v to the negative
half-moment exponent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

namespace PolygonScale
variable {K ρ Q A v p γ : ℝ} {n₀ : ℕ}

theorem tip_cost (h : PolygonScale K ρ n₀ Q) (hK : 0 ≤ K) (hv : v ∈ Ioc (0:ℝ) 1)
    (A : ℝ) :
    K * ((order Q v : ℝ) ^ (-(1/2:ℝ)) + width A Q v * (order Q v : ℝ) ^ A) ≤
      1/2 * v ^ (4:ℝ) := by
  have hn := h.one.trans (h.order_ge hv)
  have hn' := zero_lt_one.trans_le hn
  have hc : width A Q v * (order Q v : ℝ) ^ A ≤ (order Q v : ℝ) ^ (-(1/2 : ℝ)) := by
    rw [width, ← rpow_add hn']
    exact rpow_le_rpow_of_exponent_le hn (by linarith)
  have hf := rpow_le_rpow_of_nonpos (mul_pos h.pos (rpow_pos_of_pos hv.1 _))
    (lower Q v) (by norm_num : -(1/2:ℝ) ≤ 0)
  rw [mul_rpow h.pos.le (rpow_nonneg hv.1.le _), ← rpow_mul hv.1.le,
    show -(8:ℝ) * -(1/2) = 4 by norm_num] at hf
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hf (hc.trans hf)) hK) ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc, mul_comm K (2:ℝ)]
  exact mul_le_mul_of_nonneg_right h.cost (rpow_nonneg hv.1.le _)

theorem inverse_power (h : PolygonScale K ρ n₀ Q) (hv : v ∈ Ioc (0:ℝ) 1)
    (hA : 0 ≤ A) (hp : 0 ≤ p) :
    width A Q v ^ (-p) ≤ (2*Q) ^ ((A+2)*p) * v ^ (-(8:ℝ) * ((A+2)*p)) := by
  have hb : 0 ≤ (A+2)*p := mul_nonneg (by linarith only [hA]) hp
  rw [width, ← rpow_mul (Nat.cast_nonneg (order Q v)), neg_mul_neg,
    rpow_mul hv.1.le (-(8:ℝ)), ← mul_rpow (mul_pos two_pos h.pos).le (rpow_nonneg hv.1.le _)]
  exact rpow_le_rpow (Nat.cast_nonneg _) (h.upper hv) hb

theorem far_cost (h : PolygonScale K ρ n₀ Q) (hv : v ∈ Ioc (0:ℝ) 1)
    (hA : 0 ≤ A) (hp : 0 ≤ p) (hp' : 8 * (A+2) * p ≤ γ/2) :
    width A Q v ^ (-p) ≤ (2*Q) ^ ((A+2)*p) * v ^ (-(γ/2)) :=
  (h.inverse_power hv hA hp).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hv.1 hv.2 (by linarith only [hp']))
      (rpow_nonneg (mul_pos two_pos h.pos).le _))

theorem inverse_width (h : PolygonScale K ρ n₀ Q) (hv : v ∈ Ioc (0:ℝ) 1)
    (hA : 0 ≤ A) :
    (width A Q v)⁻¹ ≤ (2*Q) ^ (A+2) * v ^ (-(8:ℝ) * (A+2)) := by
  simpa only [rpow_neg_one, mul_one] using h.inverse_power hv hA zero_le_one

end PolygonScale

end UniqueCFT.Selection.FiniteArm
end
