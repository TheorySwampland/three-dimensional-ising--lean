module

public import UniqueCFT.Geometry.Pulse.Short.Inside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rectangle missed by the projected exterior profile

Only a quadratic bound is used outside the flat interval. The same
estimate will be used for the part of the tails below the rectangle.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set

variable {a L C ρ s x y : ℝ} {i : Rails a L}

theorem width_one (hc : 1 ≤ C) : width C ≤ 1 :=
  (width_le hc).trans ((div_le_one (by linarith only [hc])).mpr (by linarith only [hc]))

theorem depth_small (hc : 1 ≤ C) : platformDepth C < width C / 2 := by
  have hd := width_pos hc
  have hw := width_one hc
  rw [platformDepth,div_lt_iff₀ (by linarith only [hc])]
  nlinarith only [mul_le_mul_of_nonneg_left hw hd.le,
    mul_le_mul_of_nonneg_left hc hd.le,hd]

theorem depth_width (hc : 1 ≤ C) : platformDepth C ≤ width C :=
  (depth_small hc).le.trans (half_le_self (width_pos hc).le)

theorem depth_small' (hc : 1 ≤ C) (hr : 0 < ρ) : platformDepth C * ρ < ρ/(2*C) := by
  refine (mul_lt_mul_of_pos_right ((depth_small hc).trans_le
    (half_le_self (width_pos hc).le)) hr).trans_le ?_
  simpa only [one_div,div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_right (width_le hc) hr.le

theorem rectangle_clear {u : ℝ} (hc : 1 ≤ C) (hr : 0 < ρ)
    (hy : width C * ρ ≤ |y|) (hu : |u| ≤ platformDepth C * ρ) :
    (platformDepth C * ρ) * (4*C*ρ*(1+(y/ρ)^2)) < (u-y)^2 := by
  have h : 0 < C := zero_lt_one.trans_le hc
  have hd := width_pos hc
  have hw := width_one hc
  have hy' : 0 < |y| := (mul_pos hd hr).trans_le hy
  have ht : |u| < |y|/2 :=
    hu.trans_lt ((mul_lt_mul_of_pos_right (depth_small hc) hr).trans_le
      (by linarith only [hy]))
  have hs : |y|/2 < |u-y| := by
    have e := abs_sub u (u-y)
    rw [sub_sub_cancel] at e
    linarith only [ht,e]
  have hz := (sq_lt_sq₀ (by positivity : 0 ≤ |y|/2) (abs_nonneg _)).mpr hs
  rw [div_pow,sq_abs,sq_abs] at hz
  refine lt_of_le_of_lt ?_ hz
  have hw₁ : width C ^ 2 * ρ^2 ≤ y^2 := by
    rw [← mul_pow,← sq_abs y]
    exact pow_le_pow_left₀ (mul_pos hd hr).le hy _
  have hw₂ : width C ^ 2 * y^2 ≤ y^2 :=
    mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hd.le hw)
  rw [show platformDepth C * ρ * (4*C*ρ*(1+(y/ρ)^2)) =
    (width C ^ 2 * ρ^2 + width C ^ 2 * y^2)/8 by unfold platformDepth; field_simp; ring]
  linarith only [hw₁,hw₂]

namespace Platform

variable (p : Platform i C ρ s x)

theorem h_bound (y : ℝ) :
    |p.h y| ≤ 4*C*ρ*(1+(y/ρ)^2) := by
  have hc := p.room.constant
  have hr := p.room.width
  have hs := p.room.height
  have ho : 0 < C := zero_lt_one.trans_le hc
  have hu : |y|/ρ ≤ 1 + (y/ρ)^2 := by
    have he := sq_nonneg (|y/ρ|-1)
    rw [abs_div,abs_of_pos hr] at he
    have hh : (|y|/ρ)^2 = (y/ρ)^2 := by rw [div_pow,sq_abs,div_pow]
    linarith only [he,hh,sq_nonneg (y/ρ)]
  have ha : |y|/ρ + (y/ρ)^2 ≤ 2*(1+(y/ρ)^2) := by linarith only [hu]
  have ht := p.frame.tangent (y+x)
  rw [add_sub_cancel_right] at ht
  have hb := abs_le.mp (ht.trans (mul_le_mul_of_nonneg_left ha (mul_pos ho hs).le))
  have hv : s/(2*C) ≤ C*s := by
    rw [div_le_iff₀ (by positivity)]
    have hq : 1 ≤ C*(2*C) := by nlinarith only [hc]
    linarith only [mul_le_mul_of_nonneg_right hq hs.le]
  have hn : 0 < s/(2*C) := by positivity
  have he : s/(2*C) = 2 * (s/(4*C)) := by ring
  have hh : |p.roof (y+x) - i.g x - 2*p.B*y - s/(4*C)| ≤ 4*C*s*(1+(y/ρ)^2) := by
    have hq : 0 ≤ C*s*(y/ρ)^2 := by positivity
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [hb.1,p.above (y+x),hv,hn,he,hq]
    · linarith only [hb.2,p.rise (y+x),hv,hn,he,hq]
  rw [h,abs_mul,abs_of_pos (div_pos hr hs)]
  exact (mul_le_mul_of_nonneg_left hh (div_pos hr hs).le).trans_eq (by field_simp)

theorem project {z : ℂ} (hy : |z.re| ≤ platformDepth C * ρ) (hv : |z.im| ≤ platformDepth C * ρ)
    (hx : p.h y ≠ 0) : spacelike (plane z) (0,y,p.h y) := by
  have he := le_of_not_ge (fun h => hx (p.h_zero h))
  have hm := (mul_le_mul hv (p.h_bound y) (abs_nonneg _)
    ((abs_nonneg _).trans hv)).trans_lt (rectangle_clear p.room.constant p.room.width he hy)
  rw [← abs_mul] at hm
  simp only [spacelike,plane,sub_zero]
  linarith only [(le_abs_self _).trans_lt hm,sq_nonneg z.im]

end Platform
end UniqueCFT.Geometry.Pulse.Short
end
