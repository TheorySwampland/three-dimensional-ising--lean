module

public import UniqueCFT.Entropy.Inner.Far.Column
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scales in the column comparison. The common cap radius is much
smaller than the thickness of the column. Both ends of the column
extend far beyond the rounded shoulder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Real

variable {g : Column} {θ : ℝ}

namespace Valid

variable (h : g.Valid)
include h

theorem b_small : g.b ≤ 1 := by linarith only [h.aperture.2,h.edge.2]
theorem beta_small : g.β ≤ 1 := by linarith only [h.aperture.2]
theorem half_range : g.β/2 ∈ Ioo 0 π :=
  ⟨half_pos h.aperture.1,by linarith only [h.aperture.2,pi_gt_three]⟩

theorem far_end : 100 * g.N ≤ g.L' := by
  have hh := rpow_le_rpow_of_nonpos h.aperture.1 h.aperture.2
    (by norm_num : -(1/3 : ℝ) ≤ 0)
  have he : (1/1000000 : ℝ) ^ (-(1/3 : ℝ)) = 100 := by
    rw [show (1/1000000 : ℝ) = (1/100 : ℝ) ^ (3 : ℝ) by norm_num, ← rpow_mul (by norm_num),
      show (3:ℝ) * -(1/3) = -1 by norm_num, rpow_neg_one]
    norm_num
  rw [he] at hh
  exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hh h.scale.le)

theorem order_end : g.L' ≤ g.L := by
  have he : g.b ≤ g.β := by linarith only [h.edge.1,h.edge.2]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos h.edge.1 he (by norm_num : -(1/3 : ℝ) ≤ 0)) h.scale.le

theorem end_pos : 0 < g.L' := by linarith only [h.far_end,h.scale]
theorem length_pos : 0 < g.L := h.end_pos.trans_le h.order_end

theorem slope_span : g.β * g.L' ≤ g.N/1000 := by
  have hh := rpow_le_rpow h.aperture.1.le h.aperture.2 (by norm_num : 0 ≤ (2/3 : ℝ))
  have he : (1/1000000 : ℝ) ^ (2/3 : ℝ) = 1/10000 := by
    rw [show (1/1000000 : ℝ) = (1/100 : ℝ) ^ (3 : ℝ) by norm_num, ← rpow_mul (by norm_num),
      show (3:ℝ) * (2/3) = 2 by norm_num]
    norm_num
  rw [he] at hh
  have hx : g.β * reach g.β = g.β ^ (2/3 : ℝ) := by
    simpa only [reach, rpow_one, show (1:ℝ) + -(1/3) = 2/3 by norm_num] using
      (rpow_add h.aperture.1 1 (-(1/3 : ℝ))).symm
  rw [L',mul_left_comm,hx]
  linarith only [mul_le_mul_of_nonneg_left hh h.scale.le,h.scale]

theorem depth_eq : g.ρ = g.N * g.b^(3/4 : ℝ) / 10000 := by
  have hx : g.b * g.b^(1/12 : ℝ) * reach g.b = g.b^(3/4 : ℝ) := by
    unfold reach
    have hh := rpow_add h.edge.1 1 (1/12 : ℝ)
    rw [rpow_one] at hh
    rw [← hh, ← rpow_add h.edge.1, show (1:ℝ) + 1/12 + -(1/3) = 3/4 by norm_num]
  rw [ρ,tilt,L,← hx]
  ring

theorem depth_pos : 0 < g.ρ := by
  rw [h.depth_eq]
  exact div_pos (mul_pos h.scale (rpow_pos_of_pos h.edge.1 _)) (by norm_num)

theorem depth_le : g.ρ ≤ g.N/10000 := by
  rw [h.depth_eq]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right h.scale.le
    (rpow_le_one h.edge.1.le h.b_small (by norm_num))) (by norm_num)

theorem cos_lower (hθ : θ ∈ Icc 0 (g.β/2)) : 1/2 ≤ cos θ := by
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith only [pi_pos])
    (by linarith only [hθ.2,h.aperture.2,pi_gt_three])

theorem cos_pos (hθ : θ ∈ Icc 0 (g.β/2)) : 0 < cos θ :=
  (by norm_num : (0:ℝ) < 1/2).trans_le (h.cos_lower hθ)

theorem tangent_le (hθ : θ ∈ Icc 0 (g.β/2)) : tan θ ≤ g.β := by
  rw [tan_eq_sin_div_cos, div_le_iff₀ (h.cos_pos hθ)]
  exact ((sin_le hθ.1).trans hθ.2).trans ((show g.β/2 = g.β*(1/2) by ring).trans_le
    (mul_le_mul_of_nonneg_left (h.cos_lower hθ) h.aperture.1.le))

theorem tangent_nonneg (hθ : θ ∈ Icc 0 (g.β/2)) : 0 ≤ tan θ := by
  rw [tan_eq_sin_div_cos]
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1
    (hθ.2.trans h.half_range.2.le)) (h.cos_pos hθ).le

theorem depth_slope : 100 * g.ρ ≤ g.β*g.L' := by
  have h₁ := rpow_le_rpow h.edge.1.le
    (show g.b ≤ g.β by linarith only [h.edge.1,h.edge.2]) (by norm_num : 0 ≤ (3/4:ℝ))
  have h₂ := rpow_le_rpow_of_exponent_ge h.aperture.1 h.beta_small
    (by norm_num : (2/3 : ℝ) ≤ 3/4)
  have hx : g.β * reach g.β = g.β ^ (2/3 : ℝ) := by
    simpa only [reach, rpow_one, show (1:ℝ) + -(1/3) = 2/3 by norm_num] using
      (rpow_add h.aperture.1 1 (-(1/3 : ℝ))).symm
  rw [h.depth_eq,L',mul_left_comm g.β,hx]
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans h₂) h.scale.le,
    mul_pos h.scale (rpow_pos_of_pos h.edge.1 (3/4:ℝ))]

theorem tilt_pos : 0 < tilt g.b :=
  div_pos (mul_pos h.edge.1 (rpow_pos_of_pos h.edge.1 _)) (by norm_num)

theorem tilt_le : tilt g.b ≤ g.β/100 := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 100)
  exact (mul_le_of_le_one_right h.edge.1.le (rpow_le_one h.edge.1.le h.b_small
    (by norm_num : 0 ≤ (1/12 : ℝ)))).trans (by linarith only [h.edge.1,h.edge.2])

theorem tilt_span : tilt g.b * g.L ≤ g.N/100 := by
  have he := h.depth_le
  unfold ρ at he
  linarith only [he]

theorem skew_pos : 0 < skew g.β :=
  div_pos zero_lt_one (mul_pos (by norm_num) (rpow_pos_of_pos h.aperture.1 _))

theorem skew_le : skew g.β ≤ 1/32 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_mul_of_one_le_right (by norm_num) (one_le_rpow_of_pos_of_le_one_of_nonpos
    h.aperture.1 h.beta_small (by norm_num : -(1/3 : ℝ) ≤ 0))

theorem skew_span : skew g.β * g.L' = g.N/32 := by
  have he : 0 < reach g.β := rpow_pos_of_pos h.aperture.1 _
  rw [skew,L']
  field_simp

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
