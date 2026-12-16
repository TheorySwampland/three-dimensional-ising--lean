module

public import UniqueCFT.Geometry.Roll.ForwardAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Coordinates for the two folded cuts. The positive and negative
tests have distinct tilts. A uniform portion of the angular margin is
left free at both intersections with the unit circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real

variable {d ψ x κ k h : ℝ} {z : ℂ}

private theorem radial_im (hz : 1 < ‖z‖) (he : |z.re| ≤ 1/8) : 7/8 < |z.im| := by
  linarith only [hz,he,Complex.norm_le_abs_re_add_abs_im z]

theorem rear_external_image (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32)
    (hz : z ∈ g x '' rear d ψ) : 1 < ‖z‖ := by
  obtain ⟨w,hw,rfl⟩ := hz
  exact (g_out (by linarith only [hx]) (image_rear_den hd hx (subset_closure hw))).mpr
    (lt_of_not_ge fun he => hw.2 (mem_closedBall_zero_iff.mpr he))

theorem linear_bent (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3) (hκ : κ ∈ Ioc 0 1)
    (hx : x ∈ Ioc 0 (κ/2048)) (hh : h ≤ x/2) :
    (∀ z ∈ linear κ h, κ/20 ≤ bent (-(κ/8)) z ∧ ‖z‖ ≤ 16) ∧
    (∀ z ∈ g x '' rear d ψ, bent (-(κ/8)) z ≤ -(κ/20) ∧ ‖z‖ ≤ 16) := by
  have hg : |-(κ/8)| ≤ 1/8 := by
    rw [abs_neg,abs_of_pos (div_pos hκ.1 (by norm_num))]
    linarith only [hκ.2]
  have h₀ := (bent_norm hg).2
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  constructor
  · intro z hz
    have hr := linear_right ⟨hκ.1.le,hκ.2⟩ hz
    have hn := mem_ball_zero_iff.mp (linear_ball hκ.1.le hz)
    have hu : ‖z‖ ≤ 2 := by linarith only [hn,hh,hx.2,hκ.2]
    refine ⟨?_,by linarith only [hu]⟩
    unfold bent
    linarith only [mul_le_mul h₀.1 hr.le hκ.1.le (Real.sqrt_nonneg _),
      mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hu) hκ.1.le,hκ.1]
  intro z hz
  refine ⟨?_,mem_closedBall_zero_iff.mp (image_rear_bound hd hx' ψ hz)⟩
  have hr := rear_right_bound hd hp hx' hz
  rw [abs_of_pos hx.1] at hr
  unfold bent
  rcases le_total z.re (-(κ/8)) with he|he
  · linarith only [mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (1-(-(κ/8))^2)),
      mul_le_mul_of_nonneg_right h₀.1 hκ.1.le,mul_nonneg hκ.1.le (abs_nonneg z.im),hκ.1]
  have hi := radial_im (rear_external_image hd hx' hz)
    (abs_le.mpr ⟨by linarith only [he,hκ.2],by linarith only [hr,hx.2,hκ.2]⟩)
  have hb : √(1-(-(κ/8))^2)*z.re ≤ 113*x :=
    (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)).trans
      (mul_le_of_le_one_left (by linarith only [hx.1]) h₀.2)
  linarith only [hb,hx.2,mul_le_mul_of_nonneg_left hi.le hκ.1.le,hκ.1]

private theorem negative_rear (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : x ∈ Ioc 0 (1/32)) (hz : z ∈ g (-x) '' rear d ψ) :
    z.re ≤ -(x*(1+‖z‖^2))/2 := by
  obtain ⟨w,hw,rfl⟩ := hz
  have hx' : |-x| < 1 := by rw [abs_neg,abs_of_pos hx.1]; linarith only [hx.2]
  have he := rear_den hd (show x ∈ Ioo 0 (1/8) from
    ⟨hx.1,by linarith only [hx.2]⟩) (subset_closure hw)
  have hv := g_inv_den hx' he
  rw [neg_neg] at hv
  have hi := g_inv hx' he
  rw [neg_neg] at hi
  have hr := g_re hv
  rw [hi] at hr
  have hs := rear_shift hd hp (show x ∈ Ioo 0 (1/8) from
    ⟨hx.1,by linarith only [hx.2]⟩) (subset_closure hw)
  have hn := mul_nonpos_of_nonpos_of_nonneg (rear_left hd hp (subset_closure hw))
    (den_pos hv).le
  have hm := mul_nonpos_of_nonneg_of_nonpos (unit_gap
    (show |x| < 1 by rwa [abs_neg] at hx')).le (hs.trans (neg_nonpos.mpr hx.1.le))
  linarith only [hr,hn,hm]

theorem front_bent (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k) (hh : k+h ≤ x/2) :
    (∀ z ∈ front d k h, x/20 ≤ bent (3*x/4) z ∧ ‖z‖ ≤ 16) ∧
    (∀ z ∈ g (-x) '' rear d ψ, bent (3*x/4) z ≤ -(x/20) ∧ ‖z‖ ≤ 16) := by
  have hg : |3*x/4| ≤ 1/8 := by
    rw [abs_of_pos (by linarith only [hx.1] : 0 < 3*x/4)]
    linarith only [hx.2]
  have hm := (bent_norm hg).2
  have hl : 7/8 ≤ √(1-(3*x/4)^2) := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) hg 2
    rw [sq_abs] at hb
    apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 7/8) (Real.sqrt_nonneg _)).mp
    linarith only [(bent_norm hg).1,hb]
  constructor
  · intro z hz
    have hr := front_right (by linarith only [hd.1]) hk (by linarith only [hh,hx.2]) hz
    obtain ⟨s,hs,_⟩ := hz.1
    have hn := mem_ball_zero_iff.mp (front_ball (by linarith only [hd.1])
      (by linarith only [hh,hx.2,hs.1,hs.2]) hz)
    refine ⟨?_,by linarith only [hn,hh,hx.2,hk]⟩
    unfold bent
    rcases le_total z.re (1/8) with he|he
    · have hi := radial_im (lt_of_not_ge fun hn => hz.2 (mem_closedBall_zero_iff.mpr hn))
        (abs_le.mpr ⟨by linarith only [hr,hh,hx.2],he⟩)
      have hu := mul_le_mul_of_nonneg_left (show -(x/2) ≤ z.re by linarith only [hr,hh])
        (Real.sqrt_nonneg (1-(3*x/4)^2))
      linarith only [hu,mul_le_mul_of_nonneg_right hm.2 hx.1.le,
        mul_le_mul_of_nonneg_left hi.le hx.1.le,hx.1]
    linarith only [mul_le_mul hl he (by norm_num) (Real.sqrt_nonneg _),
      mul_nonneg hx.1.le (abs_nonneg z.im),hx.2]
  intro z hz
  have hx' : |-x| ≤ 1/32 := by rw [abs_neg,abs_of_pos hx.1]; exact hx.2
  refine ⟨?_,mem_closedBall_zero_iff.mp (image_rear_bound hd hx' ψ hz)⟩
  have he := negative_rear hd hp hx hz
  have hi : 2*|z.im| ≤ 1+‖z‖^2 := by
    linarith only [sq_nonneg (‖z‖-1),Complex.abs_im_le_norm z]
  have hb := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (1-(3*x/4)^2))
  have hd' := mul_le_mul_of_nonneg_right hl (mul_nonneg hx.1.le
    (add_nonneg zero_le_one (sq_nonneg ‖z‖)))
  unfold bent
  linarith only [hb,hd',mul_le_mul_of_nonneg_left hi hx.1.le,
    mul_nonneg hx.1.le (sq_nonneg ‖z‖),hx.1]

end UniqueCFT.Geometry.Roll
end
