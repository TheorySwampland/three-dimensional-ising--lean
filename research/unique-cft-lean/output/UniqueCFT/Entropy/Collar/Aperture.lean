module

public import UniqueCFT.Geometry.Roll.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One straight sweep handles all angles from δ to b. Its speed on
the test arc retains a linear factor in the angle from the contact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Probe

open Set Real

def axis (b : ℝ) := π/2-3*b/2

def tilt (δ : ℝ) := δ/4

def slope (b δ : ℝ) := cos (3*b/2-δ/2)

def margin (b δ : ℝ) := b*δ/32

structure Valid (b δ : ℝ) : Prop where
  width : b ∈ Ioc 0 (1/1024)
  cut : δ ∈ Ioo 0 (b/4)

variable {b δ φ x : ℝ}

private theorem angle_sin (hx : x ∈ Icc 0 (1/2)) : x/2 ≤ sin x := by
  have hc : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
  have hs := mul_le_sin hx.1 (by linarith only [hx.2,two_le_pi] : x ≤ π/2)
  linarith only [hs,mul_le_mul_of_nonneg_right hc hx.1]

private theorem angle_cos (hx : x ∈ Icc 0 (1/2)) : 1/2 ≤ cos x := by
  linarith only [one_sub_sq_div_two_le_cos (x := x),pow_le_pow_left₀ hx.1 hx.2 2]

namespace Valid

variable (h : Valid b δ)
include h

theorem range : 8*b ∈ Icc 0 (1/128) :=
  ⟨by linarith only [h.width.1],by linarith only [h.width.2]⟩

theorem shift_pos : 0 < sin (tilt δ) := by
  have hh : tilt δ ∈ Ioc 0 (1/2) :=
    ⟨by unfold tilt; linarith only [h.cut.1],by unfold tilt; linarith only [h.cut.2,h.width.2]⟩
  exact (half_pos hh.1).trans_le (angle_sin (Ioc_subset_Icc_self hh))

theorem shift_cos : 0 ≤ cos (tilt δ) := by
  refine (by norm_num : (0:ℝ) ≤ 1/2).trans (angle_cos ?_)
  unfold tilt
  constructor <;> linarith only [h.cut.1,h.cut.2,h.width.2]

theorem margin_pos : 0 < margin b δ := div_pos (mul_pos h.width.1 h.cut.1) (by norm_num)

private theorem angles :
    0 < 3*b/2-δ/2 ∧ 3*b/2-δ/2 < 3*b/2-δ/4 ∧ 3*b/2-δ/4 ≤ 1/2 := by
  constructor
  · linarith only [h.width.1,h.cut.2]
  constructor <;> linarith only [h.cut.1,h.width.2]

theorem slope_mem : slope b δ ∈ Ioo 0 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := h.angles
  refine ⟨(by norm_num : (0:ℝ) < 1/2).trans_le (angle_cos ⟨h₁.le,h₂.le.trans h₃⟩),?_⟩
  rw [slope,← cos_zero]
  exact strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ ⟨h₁.le,by linarith only [h₂,h₃,two_le_pi]⟩ h₁

theorem direction :
    0 < cos (axis b+tilt δ) ∧ 4*cos (axis b+tilt δ) ≤ 8*b ∧
    1/2 ≤ sin (axis b+tilt δ) ∧ sin (axis b+tilt δ) < slope b δ := by
  obtain ⟨h₁,h₂,h₃⟩ := h.angles
  have hp := h₁.trans h₂
  have hu := h₃.trans (by linarith only [two_le_pi] : (1/2:ℝ) ≤ π)
  rw [show axis b+tilt δ = π/2-(3*b/2-δ/4) by unfold axis tilt; ring,
    cos_pi_div_two_sub,sin_pi_div_two_sub]
  exact ⟨(half_pos hp).trans_le (angle_sin ⟨hp.le,h₃⟩),
    by linarith only [sin_le hp.le,h.cut.1,h.width.1],
    angle_cos ⟨hp.le,h₃⟩,
    strictAntiOn_cos ⟨h₁.le,h₂.le.trans hu⟩ ⟨hp.le,hu⟩ h₂⟩

theorem lower (hφ : φ ∈ Icc δ b) :
    b*φ/16 ≤ sin (axis b+φ)-slope b δ := by
  let u := (3*b-φ-δ/2)/2
  let v := (φ-δ/2)/2
  have hu : b/2 ≤ u := by unfold u; linarith only [hφ.2,h.cut.2,h.width.1]
  have hv : φ/4 ≤ v := by unfold v; linarith only [hφ.1]
  have hp := h.cut.1.trans_le hφ.1
  have h₁ := angle_sin (show u ∈ Icc 0 (1/2) from ⟨(half_pos h.width.1).le.trans hu,
    by unfold u; linarith only [h.width.2,h.cut.1,hp]⟩)
  have h₂ := angle_sin (show v ∈ Icc 0 (1/2) from
    ⟨(by linarith only [hp,hv]),by unfold v; linarith only [hφ.2,h.width.2,h.cut.1]⟩)
  have h₃ : b/4 ≤ sin u := by linarith only [hu,h₁]
  have h₄ : φ/8 ≤ sin v := by linarith only [hv,h₂]
  rw [show axis b+φ = π/2-(u-v) by unfold axis u v; ring,sin_pi_div_two_sub,
    slope,show 3*b/2-δ/2 = u+v by unfold u v; ring,cos_sub,cos_add]
  linarith only [mul_le_mul h₃ h₄ (by linarith only [hp]) (by linarith only [h₃,h.width.1])]

theorem speed (hφ : φ ∈ Icc δ b) :
    b/16*sin φ ≤ sin (axis b+φ)-slope b δ := by
  linarith only [h.lower hφ,mul_le_mul_of_nonneg_left (sin_le (h.cut.1.trans_le hφ.1).le)
    h.width.1.le]

theorem sector (hφ : φ ∈ Icc δ b) :
    axis b + φ ∈ Roll.Linear.sector (slope b δ) (margin b δ) := by
  constructor
  · unfold axis
    constructor <;> linarith only [hφ.1,hφ.2,h.width.1,h.width.2,h.cut.1,two_le_pi]
  unfold margin
  linarith only [h.lower hφ,mul_pos h.width.1 h.cut.1,mul_le_mul_of_nonneg_left hφ.1 h.width.1.le]

end Valid
end UniqueCFT.Geometry.Collar.Probe
end
