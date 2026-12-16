module

public import UniqueCFT.Geometry.Roll.Forward
public import UniqueCFT.Geometry.Roll.ForwardFraction
import Mathlib.Tactic.Linarith

/-! A disk automorphism near the identity sends every straight
shrinking disk into the circular disk at the very same arclength.
This gives the forward-wing inclusion without a boundary derivative
or a choice of nearest radial root. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric

variable {d κ h x s : ℝ} {z : ℂ}

theorem forward_disk (hd : 1 ≤ d) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hx : |x| ≤ κ/1024) (hs : 0 < s) (hs' : s ≤ κ/128)
    (hz : dist z (s:ℂ) < 1-κ*s) :
    dist (g x z) (center d (-(s/d))) < 1 := by
  have hx' : |x| ≤ 1/4 := by linarith only [hx,hκ']
  have hs₁ : s ≤ 1 := by linarith only [hs',hκ']
  have hl : ‖z-(s:ℂ)‖ < 1-κ*s := by rwa [dist_eq_norm] at hz
  have hh := mul_pos hκ hs
  have hu : ‖z-(s:ℂ)‖ ≤ 2 := by linarith only [hl,hh]
  have hz' : ‖z‖ ≤ 2 := by
    have he := norm_sub_norm_le z (s:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at he
    linarith only [hl,hh,he,hs₁]
  have hp := forward_contraction hx' hh hl
  have hi := forward_increment hx' hz' hu
  rw [sub_sub_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at hi
  have hc := center_linear hd hs.le hs₁
  have hinc : ‖g x z - (s:ℂ)‖ ≤ 32 * |x| * s + ‖g x (z-s)‖ := by
    have ha := norm_sub_norm_le (g x z - s) (g x (z-s))
    rw [sub_right_comm] at ha
    linarith only [ha,hi]
  have ht := dist_triangle (g x z) (s:ℂ) (center d (-(s/d)))
  rw [dist_comm (s:ℂ),dist_eq_norm (g x z) (s:ℂ),dist_eq_norm (center d (-(s/d)))] at ht
  linarith only [ht,hinc,hp,hc,mul_le_mul_of_nonneg_right hx hs.le,
    mul_le_mul_of_nonneg_right hs' hs.le,hh]

theorem forward_image (hd : 1 ≤ d) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hx : |x| ≤ κ/1024) (hh : h ≤ κ/128) :
    g x '' linear κ h ⊆ front d 0 h := by
  rintro _ ⟨z,hz,rfl⟩
  have hz' : ‖z‖ ≤ 2 := by
    have hm := linear_ball hκ.le hz
    rw [mem_ball,dist_zero_right] at hm
    linarith only [hm,hh,hκ']
  obtain ⟨⟨s,hs,hl⟩,ho⟩ := hz
  simp only [mem_closedBall,dist_zero_right,not_le] at ho
  have hs' : 0 < s := hs.1.lt_of_ne fun he => by
    subst s
    simp only [Complex.ofReal_zero,dist_zero_right,mul_zero,sub_zero] at hl
    exact ho.not_ge hl.le
  have hx' : |x| ≤ 1/4 := by linarith only [hx,hκ']
  refine ⟨⟨s,hs,?_⟩,?_⟩
  · rw [zero_mul,add_zero]
    exact forward_disk hd hκ hκ' hx hs' (hs.2.trans hh) hl
  · rw [mem_closedBall,dist_zero_right,not_le]
    exact (g_out (by linarith only [hx'] : |x| < 1) (forward_den hx' hz')).mpr ho

end UniqueCFT.Geometry.Roll
end
