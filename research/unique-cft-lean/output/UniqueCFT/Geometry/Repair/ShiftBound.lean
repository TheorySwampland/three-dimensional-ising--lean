module

public import UniqueCFT.Geometry.Repair.Local
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The change of contact along a circle preserves its signed power.
A point on the nonnegative side of the new tangent coordinates moves
upwards, so every smaller comparison disk on that side remains valid. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set Real Metric CapGraph

variable {s r t u L : ℝ} {z : ℂ}

theorem shift_re (r t : ℝ) (z : ℂ) :
    (chart r t z).re = cos t*z.re - sin t*(r+z.im) := by
  rw [chart_eq,Complex.add_re,turn_re,cos_neg,sin_neg]
  dsimp only
  ring

theorem shift_im (r t : ℝ) (z : ℂ) :
    (chart r t z).im = sin t*z.re + cos t*(r+z.im) - r := by
  rw [chart_eq,Complex.add_im,turn_im,cos_neg,sin_neg]
  dsimp only
  ring

theorem shift_radius (r t : ℝ) (z : ℂ) : edge r (chart r t z) = edge r z := by
  rw [edge,edge,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
    shift_re,shift_im]
  linarith only [congrArg (fun a => (z.re^2+(r+z.im)^2)*a) (sin_sq_add_cos_sq t)]

theorem shift_norm (hr : 0 < r) (ht : 0 ≤ t) (z : ℂ) :
    ‖chart r t z‖ ≤ ‖z‖ + r*t := by
  have he : ‖(⟨-(r*sin t),-(r*(1-cos t))⟩:ℂ)‖ ≤ r*t := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr.le ht),Complex.sq_norm,Complex.normSq_apply]
    dsimp only
    linarith only [congrArg (fun a => r^2*a) (sin_sq_add_cos_sq t),
      mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := t)) (sq_nonneg r)]
  rw [chart_eq]
  exact (norm_add_le _ _).trans (add_le_add (turn_norm _ _).le he)

theorem shift_high (ht : 0 ≤ sin t) (hc : 0 < cos t)
    (hy : -r ≤ z.im) (hx : 0 ≤ (chart r t z).re) :
    z.im ≤ (chart r t z).im := by
  rw [shift_re] at hx
  rw [shift_im]
  have hp : 0 ≤ r+z.im := by linarith only [hy]
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_left (sub_nonneg.mp hx) ht,
    congrArg (fun a => (r+z.im)*a) (sin_sq_add_cos_sq t),
    mul_le_of_le_one_left hp (cos_le_one t)]

theorem shift_disk (ht : 0 ≤ sin t) (hc : 0 < cos t)
    (hy : -r ≤ z.im) (hx : 0 ≤ (chart r t z).re) (hu : u ≤ r)
    (hd : edge u z < 0) : edge u (chart r t z) < 0 := by
  have he := shift_radius r t z
  unfold edge at he hd ⊢
  linarith only [he,hd,mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr (shift_high ht hc hy hx))]

theorem shift_span (hr : 0 < r) (hL : L ∈ Ioc 0 (1/2))
    (ht : t ∈ Icc 0 (L/2)) (hx : 0 ≤ z.re) (hy : z.im ≤ r/2) :
    -(chart r t z).re ≤ r*sin L := by
  have hu : L/2 ≤ π/2 := by linarith only [hL.2,two_le_pi]
  have hp := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (hu.trans (half_le_self pi_pos.le)))
  have hc := cos_nonneg_of_mem_Icc
    (show t ∈ Icc (-(π/2)) (π/2) from
      ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans ht.1,ht.2.trans hu⟩)
  have hm := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans ht.1) hu ht.2
  have he : 3/4 ≤ cos (L/2) := by
    linarith only [one_sub_sq_div_two_le_cos (x := L/2),pow_le_pow_left₀ hL.1.le hL.2 2]
  have hh : 3/2*sin t ≤ sin L := by
    have hs := sin_two_mul (L/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hs
    linarith only [hs,hm,mul_le_mul_of_nonneg_right he (hp.trans hm)]
  rw [shift_re]
  linarith only [mul_nonneg hc hx,mul_le_mul_of_nonneg_left hy hp,
    mul_le_mul_of_nonneg_left hh hr.le]

end UniqueCFT.Geometry.RepairArc
end
