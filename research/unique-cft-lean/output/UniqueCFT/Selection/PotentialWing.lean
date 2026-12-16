module

public import UniqueCFT.Geometry.ArcTail
import Mathlib.Tactic.Linarith

/-! The outer part of a two-wing force after trimming at one quarter
of the final angle. The comparison includes the whole outer ray.
This is the estimate needed when a wing grows from half its angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Real UniqueCFT.Geometry
open scoped Interval

/-- The sine weight outside the inner quarter is controlled by the
work weight divided by the final angle. -/
theorem quarter_weight {β φ : ℝ} (hb : 0 < β) (hp : β < π) (h : φ ∈ Icc (β / 4) β) :
    β * sin φ ≤ 8 * (1 - cos φ) := by
  rcases le_total φ (β / 2) with hu | hu
  · have hw := tail_weight (half_pos hb) ((half_lt_self hb).trans hp)
      (show φ ∈ Icc (β / 2 / 2) (β / 2) from ⟨by linarith only [h.1], hu⟩)
    linarith only [hw]
  · linarith only [tail_weight hb hp (show φ ∈ Icc (β / 2) β from ⟨hu, h.2⟩),
      cos_le_one φ]

/-- The force of a ray and the part of an arc outside a cutoff. -/
def outerForce (N s β ray : ℝ) (gap : ℝ → ℝ) (x : ℝ) : ℝ :=
  N * sin β * ray + N ^ 2 * s * ∫ φ in x..β, sin φ * gap φ

/-- Sine integral on a subinterval of the full contact arc. -/
theorem arc_subinterval {β x y : ℝ} {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 β)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ β) :
    IntervalIntegrable f volume x y := by
  apply hi.mono_set
  rw [uIcc_of_le hxy, uIcc_of_le (hx.trans (hxy.trans hy))]
  exact Icc_subset_Icc hx hy

/-- Only the equal-angle work is used in controlling the discarded part
of the force. -/
theorem outerForce.le_work (w : ArcTail) {x : ℝ} (hx : x ∈ Icc (w.β / 4) w.β) :
    outerForce w.N w.s w.β w.ray w.gap x ≤ 8 * w.work / (w.s * w.β) := by
  have h₀ : 0 ≤ x := (div_nonneg w.β_pos.le (by norm_num : (0 : ℝ) ≤ 4)).trans hx.1
  have h₁ := arc_subinterval w.sine h₀ hx.2 le_rfl
  have h₂ := arc_subinterval w.weight h₀ hx.2 le_rfl
  have h₃ := intervalIntegral.integral_mono_on hx.2 (h₁.const_mul w.β) (h₂.const_mul 8)
    (fun φ hφ => by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (quarter_weight w.β_pos w.β_lt ⟨hx.1.trans hφ.1, hφ.2⟩)
        (w.nonneg φ ⟨h₀.trans hφ.1, hφ.2⟩))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h₃
  have h₄ := intervalIntegral.integral_mono_interval h₀ hx.2 le_rfl (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
    exact mul_nonneg (sub_nonneg.mpr (cos_le_one φ)) (w.nonneg φ (Ioc_subset_Icc_self hφ))) w.weight
  have hs := sin_nonneg_of_nonneg_of_le_pi w.β_pos.le w.β_lt.le
  have hr := mul_nonneg (mul_nonneg (mul_nonneg w.N_pos.le w.s_pos.le) hs) w.ray_nonneg
  have hc : w.β ≤ 8 * tan (w.β / 2) := by
    linarith only [w.β_pos, le_tan (half_pos w.β_pos).le
      (show w.β / 2 < π / 2 by linarith only [w.β_lt])]
  rw [le_div_iff₀ (mul_pos w.s_pos w.β_pos), outerForce, ArcTail.work]
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_left h₄ (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right hc hr,
    mul_le_mul_of_nonneg_left h₅ (sq_nonneg (w.N * w.s))]

/-- Comparison of two outer forces. Only the upper envelope must be
nonnegative on the far part of its arc. -/
theorem outerForce.mono {N s β ray₁ ray₂ x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hN : 0 ≤ N) (hs : 0 ≤ s) (hx : 0 ≤ x) (hb : x ≤ β) (hp : β ≤ π)
    (hr : ray₁ ≤ ray₂)
    (hi : IntervalIntegrable (fun φ => sin φ * g₁ φ) volume x β)
    (hj : IntervalIntegrable (fun φ => sin φ * g₂ φ) volume x β)
    (hg : ∀ φ ∈ Icc x β, g₁ φ ≤ g₂ φ) :
    outerForce N s β ray₁ g₁ x ≤ outerForce N s β ray₂ g₂ x := by
  have hu := sin_nonneg_of_nonneg_of_le_pi (hx.trans hb) hp
  unfold outerForce
  refine add_le_add (mul_le_mul_of_nonneg_left hr (mul_nonneg hN hu))
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hs))
  exact intervalIntegral.integral_mono_on hb hi hj fun φ hφ =>
    mul_le_mul_of_nonneg_left (hg φ hφ) (sin_nonneg_of_nonneg_of_le_pi
      (hx.trans hφ.1) (hφ.2.trans hp))

end UniqueCFT.Selection
end
