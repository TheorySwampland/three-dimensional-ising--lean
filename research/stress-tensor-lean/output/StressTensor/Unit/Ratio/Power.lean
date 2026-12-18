module

public import StressTensor.Unit.Ratio.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extract the physical volume from the shell norm. The power earned
from the side-to-radius ratio must also pay the full cutoff enlargement. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit.Ratio

variable {h s R M ρ ω δ τ : ℝ} {N : ℕ}

private theorem leading (hs : 0 < s) (hR : 0 < R) (hM : 0 < M) (hρ : 0 < ρ) :
    R^3 * ((s * M / (ρ * R))^(3 + δ) * s ^ (-3 : ℝ)) =
      (s / R)^δ * M^(3 + δ) / ρ^(3 + δ) := by
  rw [Real.div_rpow (mul_pos hs hM).le (mul_pos hρ hR).le, Real.mul_rpow hs.le hM.le,
    Real.mul_rpow hρ.le hR.le, Real.div_rpow hs.le hR.le, Real.rpow_add hs,
    Real.rpow_add hR, Real.rpow_neg hs.le, Real.rpow_ofNat, Real.rpow_ofNat]
  have h₁ := Real.rpow_pos_of_pos hR δ
  have h₂ := Real.rpow_pos_of_pos hρ (3 + δ)
  field_simp

theorem leading_le (hh : 0 < h) (hs : 0 < s) (hR : 0 < R)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hw : s ≤ 2 * (h * R)) :
    R^3 * ((s * h^(-ω) / (ρ * R))^(3 + δ) * s ^ (-3 : ℝ)) ≤
      ((2 : ℝ)^δ / ρ^(3 + δ)) * h^(δ - ω * (3 + δ)) := by
  have hd : s / R ≤ 2 * h := (div_le_iff₀ hR).mpr (by rwa [mul_assoc])
  rw [leading hs hR (Real.rpow_pos_of_pos hh _) hρ]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (div_pos hs hR).le hd hδ.le) (by positivity)) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hh.le, ← Real.rpow_mul hh.le,
    mul_assoc, ← Real.rpow_add hh, neg_mul, ← sub_eq_add_neg]
  ring

theorem scaled_bound (hh : 0 < h) (hs : 0 < s) (hR : 0 < R)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hw : s ≤ 2 * (h * R)) :
    R^3 * ((s * h^(-ω) / (ρ * R))^(3 + δ) * s ^ (-3 : ℝ) +
      ((h^(-ω))^(3 - (N : ℝ)) + s ^ (-τ)) * (ρ * R) ^ (-3 : ℝ)) ≤
      ((2 : ℝ)^δ / ρ^(3 + δ)) * h^(δ - ω * (3 + δ)) +
        (h^(ω * ((N : ℝ) - 3)) + s ^ (-τ)) / ρ^3 := by
  rw [mul_add]
  refine add_le_add (leading_le hh hs hR hρ hδ hw) (le_of_eq ?_)
  rw [← Real.rpow_mul hh.le, neg_mul, ← mul_neg, neg_sub,
    Real.rpow_neg (mul_pos hρ hR).le, Real.rpow_ofNat, mul_pow]
  field_simp

theorem support_le (hh : 0 < h) (hR : 0 < R) (hw : s ≤ 2 * (h * R))
    (he : 2 * h^(1 - ω) ≤ ρ) : s * h^(-ω) ≤ ρ * R := by
  refine (mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg hh.le _)).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he hR.le))
  rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_one]
  ring

end StressTensor.Unit.Ratio
end
