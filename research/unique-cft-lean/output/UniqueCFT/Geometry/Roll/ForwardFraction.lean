module

public import UniqueCFT.Geometry.Roll.ExteriorMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative disk automorphism estimates. The change of an
increment is small relative to the increment itself, uniformly
on the doubled disk. This avoids comparing two individual errors
of the order of the displacement parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Real Set Metric

variable {x δ : ℝ} {z w : ℂ}

private theorem product_small (hx : |x| ≤ 1/4) (hz : ‖z‖ ≤ 2) : ‖(x:ℂ)*z‖ ≤ 1/2 := by
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
  linarith only [mul_le_mul hx hz (norm_nonneg _) (by norm_num)]

theorem forward_den_bounds (hx : |x| ≤ 1/4) (hz : ‖z‖ ≤ 2) :
    ‖1+(x:ℂ)*z‖ ∈ Icc (1/2:ℝ) 2 := by
  have he := product_small hx hz
  have hu := norm_add_le (1:ℂ) ((x:ℂ)*z)
  have hl := norm_sub_le (1+(x:ℂ)*z) ((x:ℂ)*z)
  rw [add_sub_cancel_right,norm_one] at hl
  rw [norm_one] at hu
  exact ⟨by linarith only [he,hl],by linarith only [he,hu]⟩

theorem forward_den (hx : |x| ≤ 1/4) (hz : ‖z‖ ≤ 2) : 1+(x:ℂ)*z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (forward_den_bounds hx hz).1)

private theorem disk_defect {x : ℝ} {z : ℂ} (h : 1+(x:ℂ)*z ≠ 0) :
    (1-‖g x z‖^2)*‖1+(x:ℂ)*z‖^2 = (1-x^2)*(1-‖z‖^2) := by
  rw [← neg_sub (‖g x z‖^2) 1,neg_mul,← den,g_defect h,
    ← neg_sub (‖z‖^2) 1,mul_neg]

theorem forward_contraction (hx : |x| ≤ 1/4) (hδ : 0 < δ) (hz : ‖z‖ < 1-δ) :
    ‖g x z‖ < 1-δ/16 := by
  have hz' : ‖z‖ ≤ 2 := by linarith only [hz,hδ]
  have hD := (forward_den_bounds hx hz').2
  have hx' : 1/2 ≤ 1-x^2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hs
    linarith only [hs]
  have hz'' : δ < 1-‖z‖^2 := by
    have hl : ‖z‖ ≤ 1 := by linarith only [hz,hδ]
    linarith only [hz,mul_le_mul_of_nonneg_left hl (norm_nonneg z)]
  have hup : δ/2 < (1-‖g x z‖^2)*‖1+(x:ℂ)*z‖^2 := by
    rw [disk_defect (forward_den hx hz')]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hx' (hδ.trans hz'').le)
    linarith only [hz'']
  have hp : 0 < 1-‖g x z‖^2 :=
    pos_of_mul_pos_left ((half_pos hδ).trans hup) (sq_nonneg _)
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2) hp.le
  linarith only [hup,hu,sq_nonneg (1-‖g x z‖)]

private theorem shift_identity (hz : 1+(x:ℂ)*z ≠ 0) (hw : 1+(x:ℂ)*w ≠ 0) :
    g x z - g x w - (z-w) =
      ((z-w)*(-(x:ℂ))*(x + z + w + x*z*w)) / ((1+x*z)*(1+x*w)) := by
  rw [eq_div_iff (mul_ne_zero hz hw),sub_mul,sub_mul,← mul_assoc (g x z),
    mul_comm (1+x*z) (1+x*w),← mul_assoc (g x w)]
  rw [g,g,div_mul_cancel₀ _ hz,div_mul_cancel₀ _ hw]
  ring

theorem forward_increment (hx : |x| ≤ 1/4) (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    ‖g x z - g x w - (z-w)‖ ≤ 32 * |x| * ‖z-w‖ := by
  have ha : ‖(x:ℂ) + z + w + x*z*w‖ ≤ 8 := by
    have hu := norm_add_le ((x:ℂ) + z + w) ((x:ℂ)*z*w)
    have hv := norm_add_le ((x:ℂ)+z) w
    have h₀ := norm_add_le (x:ℂ) z
    rw [norm_mul ((x:ℂ)*z)] at hu
    rw [Complex.norm_real,Real.norm_eq_abs] at h₀
    linarith only [hu,hv,h₀,hx,hz,hw,mul_le_mul (product_small hx hz) hw
      (norm_nonneg _) (by norm_num)]
  have hl := mul_le_mul (forward_den_bounds hx hz).1 (forward_den_bounds hx hw).1
    (by norm_num) (norm_nonneg _)
  rw [shift_identity (forward_den hx hz) (forward_den hx hw),norm_div,
    norm_mul (1+(x:ℂ)*z),norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  rw [div_le_iff₀ ((by norm_num : (0:ℝ)<1/2*(1/2)).trans_le hl)]
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ ‖z-w‖ * |x|)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  exact le_of_eq (by ring)

end UniqueCFT.Geometry.Roll
end
