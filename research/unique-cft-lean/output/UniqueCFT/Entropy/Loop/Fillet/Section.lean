module

public import UniqueCFT.Entropy.Loop.Fillet.TangentRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The joined shoulders as a monotone horizontal section. The inverse
slope in each support line is nonnegative for the small angles used in
the sweep. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real

variable {s u β y : ℝ}

theorem axis_zero (hs : 0 < s) (β : ℝ) : abscissa s β 0 = 0 := by
  rw [abscissa,reach,ite_eq_left (show 0 ≤ (2*s-0)*tan (β/2)^2 by rw [sub_zero]; positivity)]
  simp

theorem axis_mono (hs : 0 < s) (hb : β ∈ Ioc 0 (1/2:ℝ)) :
    MonotoneOn (abscissa s β) (Ici 0) := by
  intro x hx z hz hxz
  rcases (show 0 ≤ z from hz).eq_or_lt with he | he
  · rw [le_antisymm (hxz.trans_eq he.symm) hx,← he]
  obtain ⟨t,ht,ht'⟩ := reach_attained s he (tan_half_pos hb)
  have h₀ := axis_angle_cos hb
  rw [cos_half_ratio hb] at h₀
  have h₁ := (div_pos_iff_of_pos_right (by positivity : 0 < 1+tan (β/2)^2)).mp h₀
  have h₂ := (pow_le_pow_left₀ ht.1.le ht.2 2).trans (sub_nonneg.mp h₁.le)
  have h₃ : abscissa s β x ≤ tangent (2*s-x) t x := by
    rcases (show 0 ≤ x from hx).eq_or_lt with hh|hh
    · rw [← hh,axis_zero hs,tangent,sub_zero]
      have := ht.1
      positivity
    exact reach_le_tangent s hh ht
  refine h₃.trans ?_
  rw [abscissa,ht',tangent,tangent]
  apply div_le_div_of_nonneg_right _ (mul_pos two_pos ht.1).le
  linarith only [mul_nonneg (sub_nonneg.mpr hxz) (sub_nonneg.mpr h₂)]

def intercept (s u β y : ℝ) :=
  if y < 0 then -abscissa s β (-y) else abscissa u β y

theorem intercept_left (hu : 0 < u) (hs : 0 < s) (β : ℝ) (hy : 0 ≤ y) :
    intercept s u β (-y) = -abscissa s β y := by
  rcases hy.eq_or_lt with h|h
  · rw [← h,neg_zero,intercept,ite_eq_right (lt_irrefl _),axis_zero hu,axis_zero hs,neg_zero]
  rw [intercept,ite_eq_left (neg_neg_of_pos h),neg_neg]

theorem intercept_right (s u β : ℝ) (hy : 0 ≤ y) :
    intercept s u β y = abscissa u β y := by rw [intercept,ite_eq_right hy.not_gt]

theorem intercept_mono (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ)) :
    Monotone (intercept s u β) := by
  intro x z hxz
  by_cases hx : x < 0
  · by_cases hz : z < 0
    · rw [intercept,intercept,ite_eq_left hx,ite_eq_left hz]
      exact neg_le_neg (axis_mono hs hb (neg_nonneg.mpr hz.le) (neg_nonneg.mpr hx.le)
        (neg_le_neg hxz))
    have hl := axis_mono hs hb (mem_Ici.mpr (le_refl 0)) (neg_nonneg.mpr hx.le)
      (neg_nonneg.mpr hx.le)
    have hr := axis_mono hu hb (mem_Ici.mpr (le_refl 0)) (le_of_not_gt hz) (le_of_not_gt hz)
    rw [axis_zero hs] at hl
    rw [axis_zero hu] at hr
    rw [intercept,intercept,ite_eq_left hx,ite_eq_right hz]
    exact (neg_nonpos.mpr hl).trans hr
  have hz := (le_of_not_gt hx).trans hxz
  rw [intercept_right s u β (le_of_not_gt hx),intercept_right s u β hz]
  exact axis_mono hu hb (le_of_not_gt hx) hz hxz

theorem mem_joint (s u β : ℝ) (z : ℂ) :
    z ∈ joint s β u β ↔ intercept s u β z.im < z.re := by
  change ((z.im < 0 ∧ -abscissa s β (-z.im) < z.re) ∨
    (0 ≤ z.im ∧ abscissa u β z.im < z.re)) ↔ _
  rcases lt_or_ge z.im 0 with h|h
  · simp only [intercept,ite_true,h,true_and,h.not_ge,false_and,or_false]
  · simp only [intercept,ite_false,h,true_and,h.not_gt,false_and,false_or]

theorem intercept_point (s u β : ℝ) (hy : 0 ≤ y) :
    intercept s u β (point u β y).im = (point u β y).re := by
  simpa only [point,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
    sub_zero,zero_add,add_zero] using intercept_right s u β hy

theorem intercept_negative (hs : 0 < s) (hu : 0 < u) (β : ℝ) (hy : 0 ≤ y) :
    intercept s u β (-point s β y).im = (-point s β y).re := by
  simpa only [point,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.mul_re,
    Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,sub_zero,zero_add,add_zero] using intercept_left hu hs β hy

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
