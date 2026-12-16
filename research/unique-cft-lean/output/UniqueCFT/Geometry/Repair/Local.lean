module

public import UniqueCFT.Geometry.Repair.Coordinates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A circle through the origin is specified by its signed radius.
Local fractional coordinates change this radius by a scalar fraction
and reverse the sense of the inequality exactly when its denominator
is negative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Real Metric Set

def edge (s : ℝ) (z : ℂ) := ‖z‖^2 + 2*s*z.im

def Relates (D : ℝ) (c v w : ℂ) : Prop :=
  w * ((D:ℂ) + c*v) = v

variable {D s x : ℝ} {c v w : ℂ}

theorem edge_dist (s : ℝ) (v : ℂ) :
    edge s v = dist v (⟨0,-s⟩ : ℂ)^2 - s^2 := by
  simp only [edge,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

namespace Relates

variable (h : Relates D c v w)

include h

theorem regular (hd : 0 < D) : (D:ℂ) + c*v ≠ 0 := by
  intro hz
  have he : v = 0 := by rw [← show w * ((D:ℂ) + c*v) = v from h,hz,mul_zero]
  rw [he,mul_zero,add_zero] at hz
  exact hd.ne' (Complex.ofReal_eq_zero.mp hz)

theorem norm : ‖w‖^2 * ‖(D:ℂ)+c*v‖^2 = ‖v‖^2 := by
  rw [← mul_pow,← norm_mul,show w*((D:ℂ)+c*v) = v from h]

theorem real : w.re * ‖(D:ℂ)+c*v‖^2 = D*v.re + c.re*‖v‖^2 := by
  let z := (D:ℂ)+c*v
  have he : w*z = v := h
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  simp only [Complex.mul_re,Complex.mul_im] at hx hy
  calc
    _ = v.re*z.re + v.im*z.im := by
      change w.re * ‖z‖^2 = _
      rw [Complex.sq_norm,Complex.normSq_apply,← hx,← hy]
      ring
    _ = _ := by
      simp only [z,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
      ring

theorem imag : w.im * ‖(D:ℂ)+c*v‖^2 = D*v.im - c.im*‖v‖^2 := by
  let z := (D:ℂ)+c*v
  have he : w*z = v := h
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  simp only [Complex.mul_re,Complex.mul_im] at hx hy
  calc
    _ = v.im*z.re - v.re*z.im := by
      change w.im * ‖z‖^2 = _
      rw [Complex.sq_norm,Complex.normSq_apply,← hx,← hy]
      ring
    _ = _ := by
      simp only [z,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
      ring

theorem transform (he : x*(D+2*s*c.im) = s) :
    edge x w * ‖(D:ℂ)+c*v‖^2 = (1-2*x*c.im)*edge s v := by
  rw [edge,add_mul,mul_assoc (2*x),h.norm,h.imag,edge]
  linear_combination 2*v.im*he

theorem inside (hd : 0 < D) (hs : 0 < D+2*s*c.im) :
    edge (s/(D+2*s*c.im)) w < 0 ↔ edge s v < 0 := by
  have hk := h.transform (div_mul_cancel₀ s hs.ne')
  have hp := norm_pos_iff.mpr (h.regular hd)
  have hl : 0 < 1-2*(s/(D+2*s*c.im))*c.im := by
    field_simp
    linarith
  rw [← mul_lt_mul_iff_left₀ (by positivity : 0 < ‖(D:ℂ)+c*v‖^2),zero_mul,hk,mul_neg_iff]
  simp only [hl,hl.not_gt,true_and,false_and,or_false]

theorem outside (hd : 0 < D) (hs : 0 < 2*s*c.im-D) :
    edge (s/(2*s*c.im-D)) w < 0 ↔ 0 < edge (-s) v := by
  have hk := h.transform (s := -s)
    (show s/(2*s*c.im-D)*(D+2*(-s)*c.im) = -s by
      rw [show D+2*(-s)*c.im = -(2*s*c.im-D) by ring,mul_neg,div_mul_cancel₀ _ hs.ne'])
  have hp := norm_pos_iff.mpr (h.regular hd)
  have hl : 1-2*(s/(2*s*c.im-D))*c.im < 0 := by
    field_simp
    linarith
  rw [← mul_lt_mul_iff_left₀ (by positivity : 0 < ‖(D:ℂ)+c*v‖^2),zero_mul,hk,mul_neg_iff]
  simp only [hl,hl.not_gt,true_and,false_and,false_or]

theorem size (hd : 1 ≤ D) (hc : ‖c‖ ≤ 1) (hv : ‖v‖ ≤ 1/2) :
    ‖w‖ ≤ 2*‖v‖ := by
  have he : 1/2 ≤ ‖(D:ℂ)+c*v‖ := by
    refine le_trans ?_ (norm_sub_le_norm_add _ _)
    rw [Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hd),norm_mul]
    linarith only [hd,hv,mul_le_of_le_one_left (norm_nonneg v) hc]
  have hk := congrArg (‖·‖) (show w*((D:ℂ)+c*v) = v from h)
  rw [norm_mul] at hk
  linarith only [hk,mul_le_mul_of_nonneg_left he (norm_nonneg w)]

end Relates
end UniqueCFT.Geometry.RepairArc
end
