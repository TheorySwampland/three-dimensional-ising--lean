module

public import UniqueCFT.Entropy.Splice.Inward.Cavity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the narrow part of the excluded set both exterior inequalities
remain strict under a contraction toward the chosen center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Real Metric Anchor

variable (p : Track) {z : ℂ} {k : ℝ}

private theorem polar (k : ℝ) (z : ℂ) :
    ‖lift p.r p.b k z‖^2 = k^2*‖z‖^2 +
      k*(1-k)*(4*(p.b*p.r)*z.re + 2*(p.b*p.r)*z.im) + (1-k)^2*(5*(p.b*p.r)^2) := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,lift_re,lift_im]
  ring

private theorem interpolate {A B C : ℝ} (hk : k ∈ Ioo 0 (1:ℝ))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 < C) :
    0 < k^2*A + k*(1-k)*B + (1-k)^2*C :=
  add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (sq_nonneg _) ha)
      (mul_nonneg (mul_nonneg hk.1.le (sub_nonneg.mpr hk.2.le)) hb))
    (mul_pos (sq_pos_of_pos (sub_pos.mpr hk.2)) hc)

theorem push_depth (hk : k ∈ Ioo 0 (1:ℝ)) (hx : 0 < z.re) (hy : 64*|z.im| ≤ z.re)
    (hz : p.d^2 ≤ ‖z‖^2) : p.d^2 < ‖lift p.r p.b k z‖^2 := by
  have ht : p.d/2 ≤ z.re := by
    rw [← sq_le_sq₀ (half_pos p.depth).le hx.le]
    linarith only [slot hx hy,hz,sq_nonneg z.re]
  have ha := mul_le_mul p.local_width ht (half_pos p.depth).le p.length.le
  have hb := mul_le_mul_of_nonneg_left
    (show -z.re ≤ z.im by linarith only [hy,neg_le_abs z.im,hx]) p.length.le
  have hc : 0 ≤ 4*(p.b*p.r)*z.re+2*(p.b*p.r)*z.im-2*p.d^2 := by
    linarith only [ha,hb,sq_nonneg p.d]
  have hd : 0 < 5*(p.b*p.r)^2-p.d^2 := by
    linarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num) p.depth.le) p.local_width 2,
      sq_pos_of_pos p.depth]
  rw [p.polar]
  linarith only [interpolate hk (sub_nonneg.mpr hz) hc hd]

theorem push_near (hk : k ∈ Ioo 0 (1:ℝ)) (hx : 0 < z.re) (hy : 64*|z.im| ≤ z.re)
    (hz : (p.b*p.r)*z.re ≤ ‖z‖^2) :
    (p.b*p.r)*(lift p.r p.b k z).re < ‖lift p.r p.b k z‖^2 := by
  have ht : 4/5*(p.b*p.r) ≤ z.re := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [slot hx hy,hz]
  have hl : 0 ≤ 3*(p.b*p.r)*z.re+2*(p.b*p.r)*z.im-2*(p.b*p.r)^2 := by
    have ha : 2*(p.b*p.r) ≤ 3*z.re+2*z.im := by
      linarith only [hy,ht,neg_le_abs z.im,hx]
    linarith only [mul_le_mul_of_nonneg_left ha p.length.le]
  rw [p.polar,lift_re]
  linarith only [interpolate hk (sub_nonneg.mpr hz) hl
    (show 0 < 3*(p.b*p.r)^2 from mul_pos (by norm_num) (sq_pos_of_pos p.length))]

theorem push_lower (hk : k ∈ Ioo 0 (1:ℝ)) (hz : ‖z‖ ≤ 4*(p.b*p.r))
    (hd : 0 ≤ ‖z‖^2+2*p.r*z.im) :
    0 < ‖lift p.r p.b k z‖^2 + 2*p.r*(lift p.r p.b k z).im := by
  have hl : dist z (origin p.r p.b) ≤ 7*(p.b*p.r) := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [p.origin_norm,hz])
  have hm := pow_le_pow_left₀ dist_nonneg hl 2
  have hv : 0 < 5*(p.b*p.r)^2+2*p.r*(p.b*p.r)-k*dist z (origin p.r p.b)^2 := by
    linarith only [hm,mul_le_of_le_one_left (sq_nonneg (dist z (origin p.r p.b))) hk.2.le,
      mul_le_mul_of_nonneg_right p.width p.length.le,sq_pos_of_pos p.length]
  rw [lift_sq,lift_im]
  linarith only [mul_nonneg hk.1.le hd,mul_pos (sub_pos.mpr hk.2) hv]

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
