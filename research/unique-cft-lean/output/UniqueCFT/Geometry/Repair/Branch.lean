module

public import UniqueCFT.Geometry.Repair.Local
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two local circles face the same way after the change of
coordinates. The dividing line becomes a circle, but the choice
of side is immaterial in the narrow region between those dividers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Real Metric Set RepairRadius

variable {r R t : ℝ} {z v w : ℂ}

def smallRegion (r x : ℝ) (w : ℂ) : Prop :=
  if w.re < 0 then edge r w < 0 else edge x w < 0

def oldRegion (r R : ℝ) (v : ℂ) : Prop :=
  if v.re ≤ 0 then edge r v < 0 else 0 < edge (-R) v

theorem low_denom (hr : 0 ≤ r) (t : ℝ) : 1 ≤ denom r t := by
  have he : 0 ≤ angleScale r^2 - 1 := sub_nonneg.mpr
    (one_le_pow₀ (show 1 ≤ angleScale r by unfold angleScale; linarith))
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg he zero_le_two) (sub_nonneg.mpr (cos_le_one t)))

theorem small_rule (r t : ℝ) : denom r t + 2*r*(coefficient r t).im = 1+2*r/3 := by
  simp only [denom,coefficient,vertical,angleScale]
  ring

theorem large_rule (R r t : ℝ) :
    2*R*(coefficient r t).im-denom r t =
      2*R/3-1-2*(R+r)/3*(1+r/3)*(1-cos t) := by
  simp only [denom,coefficient,vertical,angleScale]
  ring

theorem large_pos (hR : R ∈ Icc (2:ℝ) 4) (hr : r ∈ Icc (2:ℝ) 4)
    (ht : 1-cos t ≤ 1/100) :
    0 < 2*R*(coefficient r t).im-denom r t := by
  have hr' : 0 ≤ r := by linarith [hr.1]
  have hR' : 0 ≤ R := by linarith [hR.1]
  have h₁ : 2*(R+r)/3 ≤ 16/3 := by linarith only [hr.2,hR.2]
  have h₂ : 1+r/3 ≤ 7/3 := by linarith only [hr.2]
  have h₃ := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by norm_num)) ht
    (sub_nonneg.mpr (cos_le_one t)) (by norm_num)
  rw [large_rule]
  linarith only [h₃,hR.1]

theorem coefficient_small (hr : r ∈ Icc (2:ℝ) 4) (ht : 1-cos t ≤ 1/100) : ‖coefficient r t‖ ≤ 1 := by
  have he : ‖coefficient r t‖^2 = denom r t / 9 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,coefficient,horizontal,vertical,denom,angleScale]
    linear_combination ((1+r/3)^2/9)*sin_sq_add_cos_sq t
  have h₁ := angleScale_bounds hr
  have hx := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 7/3).trans h₁.1) h₁.2 2
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,he,denom]
  linarith only [mul_le_mul (show (angleScale r^2-1)/2 ≤ 7 by linarith only [hx]) ht
    (sub_nonneg.mpr (cos_le_one t)) (by norm_num : (0:ℝ) ≤ 7)]

private theorem coincide (hr : 2 ≤ r) (hR : 2 ≤ R) (hv : ‖v‖ ≤ 1/2)
    (hx : |v.re| ≤ ‖v‖^2) : edge r v < 0 ↔ 0 < edge (-R) v := by
  have he : ‖v‖^2 ≤ ‖v‖/2 := by nlinarith only [hv,norm_nonneg v]
  have hi : ‖v‖^2 ≤ |v.im| := by
    have hh : ‖v‖ ≤ |v.re| + |v.im| := Complex.norm_le_abs_re_add_abs_im _
    linarith only [hx,hh,he]
  rw [edge,edge,mul_neg,neg_mul]
  rcases le_total 0 v.im with hp|hp
  · rw [abs_of_nonneg hp] at hi
    constructor <;> intro h <;>
      linarith only [h,hi,hp,sq_nonneg ‖v‖,mul_le_mul_of_nonneg_right hr hp,
        mul_le_mul_of_nonneg_right hR hp]
  rw [abs_of_nonpos hp] at hi
  have h₁ := mul_le_mul_of_nonpos_right hr hp
  have h₂ := mul_le_mul_of_nonpos_right hR hp
  rcases hp.eq_or_lt with he'|hs
  · rw [he'] at hi ⊢
    constructor <;> intro h <;> linarith only [hi,h,sq_nonneg ‖v‖]
  constructor <;> intro h <;> linarith only [h,h₁,h₂,hi,hs,sq_nonneg ‖v‖]

theorem region (hr : r ∈ Icc (2:ℝ) 4) (hR : R ∈ Icc (2:ℝ) 4)
    (ht : 1-cos t ≤ 1/100) (hv : ‖v‖ ≤ 1/2)
    (h : Relates (denom r t) (coefficient r t) v w) :
    smallRegion (small r) (outer (1-cos t) R r) w ↔ oldRegion r R v := by
  have hd := low_denom (by linarith only [hr.1] : 0 ≤ r) t
  have hp := zero_lt_one.trans_le hd
  have hc := (Complex.abs_re_le_norm _).trans (coefficient_small hr ht)
  have hu := h.inside hp (s := r) (by rw [small_rule]; linarith [hr.1])
  rw [small_rule] at hu
  have hw := h.outside hp (large_pos hR hr ht)
  rw [large_rule] at hw
  have hg := h.real
  have hm := (abs_le.mp hc)
  have hf := sq_nonneg ‖((denom r t:ℂ)+coefficient r t*v)‖
  rw [smallRegion,small,outer,oldRegion]
  split_ifs with h₁ h₂ h₂
  · exact hu
  · refine hu.trans (coincide hr.1 hR.1 hv ?_)
    rw [abs_of_nonneg (le_of_not_ge h₂)]
    linarith only [hg,mul_nonpos_of_nonpos_of_nonneg h₁.le hf,
      mul_le_mul_of_nonneg_right hm.1 (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_right hd (le_of_not_ge h₂)]
  · refine hw.trans (coincide hr.1 hR.1 hv ?_).symm
    rw [abs_of_nonpos h₂]
    linarith only [hg,mul_nonneg (le_of_not_gt h₁) hf,
      mul_le_mul_of_nonneg_right hm.2 (sq_nonneg ‖v‖),mul_le_mul_of_nonpos_right hd h₂]
  exact hw

end UniqueCFT.Geometry.RepairArc
end
