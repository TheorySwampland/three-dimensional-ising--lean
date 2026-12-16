module

public import UniqueCFT.Geometry.Pulse.ArmDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Secant parameters of a moving disk. The drift error is normalized
by the squared travel distance, including the case of two points drawn
from the same semicircle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set

variable {K R : ℝ} {b c : ℝ → ℝ}

theorem arm_secant (hK : 0 < K) (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (r s : ℝ) :
    ∃ k e : ℝ, |k| ≤ K ∧ k ^ 2 + 2 * K * |e| ≤ K ^ 2 ∧
      b s = b r + k * (s-r) ∧ c s = c r + (b r + b s) * (s-r) + e * (s-r)^2 := by
  by_cases h : s - r = 0
  · rw [sub_eq_zero.mp h]
    exact ⟨0, 0, by simpa using hK.le, by simpa using sq_nonneg K, by simp, by simp⟩
  let k := (b s - b r) / (s-r)
  let e := (c s - c r - (b r + b s) * (s-r)) / (s-r)^2
  have hk : k * (s-r) = b s - b r := div_mul_cancel₀ _ h
  have he : e * (s-r)^2 = c s - c r - (b r + b s) * (s-r) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h)
  refine ⟨k, e, ?_, ?_, by linarith only [hk], by linarith only [he]⟩
  · apply (mul_le_mul_iff_left₀ (abs_pos.mpr h)).mp
    rw [← abs_mul, hk]
    exact hb s r
  · have hd := (le_div_iff₀ (by positivity : 0 < 2*K)).mp (arm_drift hK hc hb r s)
    rw [← he, abs_mul, abs_of_nonneg (sq_nonneg (s-r)), ← hk, mul_pow] at hd
    apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero h)).mp
    linarith only [hd]

/-- Strict slack allows a positive auxiliary slope even for a straight
path, so division by the auxiliary slope is always legitimate. -/
theorem arm_slope_pos (hR : 0 < R) (hK : 0 ≤ K) (hk : K * R < 1) :
    ∃ K' : ℝ, 0 < K' ∧ K ≤ K' ∧ K' * R < 1 := by
  obtain ⟨K', hl, hu⟩ := exists_between ((lt_div_iff₀ hR).mpr hk)
  exact ⟨K', hK.trans_lt hl, hl.le, (lt_div_iff₀ hR).mp hu⟩

end UniqueCFT.Geometry.Pulse
end
