module

public import UniqueCFT.Conformal.Domain.Strip

/-! A strip parametrization of the upper half-plane. Its lower edge
traverses a prescribed interval on the real axis. Restriction to a
strictly smaller strip avoids the pole on the upper edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Complex
open scoped Real

def fromStrip (a b : ℝ) (w : ℂ) : ℂ :=
  (a + b * Complex.exp w) / (1 + Complex.exp w)

def toHalf (a b : ℝ) (z : ℂ) : ℂ := (z - a) / (b - z)

variable {a b d : ℝ} {w z : ℂ}

theorem fromStrip_real (hab : a < b) (hw : w.im = 0) :
    ∃ t ∈ Ioo a b, fromStrip a b w = t := by
  have he : Complex.exp w = (Real.exp w.re : ℂ) := by
    rw [Complex.ofReal_exp]
    exact congrArg Complex.exp (Complex.ext rfl (by simp [hw]))
  have hp := Real.exp_pos w.re
  refine ⟨(a + b * Real.exp w.re) / (1 + Real.exp w.re), ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hab hp]
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · simp only [fromStrip, he, ofReal_div, ofReal_add, ofReal_mul, ofReal_one]

theorem exp_im_pos (hw : w.im ∈ Ioo 0 π) : 0 < (Complex.exp w).im := by
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2)

theorem fromStrip_ne (hw : w.im ∈ Ico 0 π) : 1 + Complex.exp w ≠ 0 := by
  intro he
  rcases hw.1.eq_or_lt with h0 | hp
  · have hr := congrArg Complex.re he
    rw [add_re, one_re, Complex.exp_re, ← h0, Real.cos_zero, mul_one, zero_re] at hr
    linarith only [hr, Real.exp_pos w.re]
  · have hi := congrArg Complex.im he
    rw [add_im, one_im, zero_add, zero_im] at hi
    exact (exp_im_pos ⟨hp, hw.2⟩).ne' hi

theorem fromStrip_pos (hab : a < b) (hw : w.im ∈ Ioo 0 π) :
    0 < (fromStrip a b w).im := by
  have hs := norm_pos_iff.mpr (fromStrip_ne (w := w) ⟨hw.1.le, hw.2⟩)
  have he : (fromStrip a b w).im =
      (b - a) * (Complex.exp w).im / ‖1 + Complex.exp w‖ ^ 2 := by
    simp only [fromStrip, div_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
      mul_re, mul_im, normSq_eq_norm_sq]
    ring
  rw [he]
  exact div_pos (mul_pos (sub_pos.mpr hab) (exp_im_pos hw)) (sq_pos_of_pos hs)

theorem fromStrip_nonneg (hab : a < b) (hw : w.im ∈ Ico 0 π) :
    0 ≤ (fromStrip a b w).im := by
  rcases hw.1.eq_or_lt with h | h
  · obtain ⟨t, _, he⟩ := fromStrip_real hab h.symm
    rw [he, ofReal_im]
  · exact (fromStrip_pos hab ⟨h, hw.2⟩).le

theorem fromStrip_differentiable (a b : ℝ) (hd : d < π) :
    DifferentiableOn ℂ (fromStrip a b) (im ⁻¹' Icc 0 d) := by
  unfold fromStrip
  apply DifferentiableOn.div (by fun_prop) (by fun_prop)
  intro w hw
  exact fromStrip_ne ⟨hw.1, hw.2.trans_lt hd⟩

theorem upper_ne_real (a : ℝ) (hz : 0 < z.im) : z ≠ a := by
  intro he
  rw [he, ofReal_im] at hz
  exact lt_irrefl _ hz

theorem toHalf_im (a b : ℝ) (z : ℂ) :
    (toHalf a b z).im = (b - a) * z.im / ‖(b : ℂ) - z‖ ^ 2 := by
  simp only [toHalf, div_im, sub_re, sub_im, ofReal_re, ofReal_im, normSq_eq_norm_sq]
  ring

theorem toHalf_pos (hab : a < b) (hz : 0 < z.im) : 0 < (toHalf a b z).im := by
  rw [toHalf_im]
  exact div_pos (mul_pos (sub_pos.mpr hab) hz)
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (upper_ne_real b hz).symm)))

theorem fromStrip_log (hab : a < b) (hz : 0 < z.im) :
    fromStrip a b (Complex.log (toHalf a b z)) = z := by
  have hp := toHalf_pos hab hz
  have ne : toHalf a b z ≠ 0 := by
    intro h
    rw [h, zero_im] at hp
    exact lt_irrefl _ hp
  have hd : 1 + toHalf a b z ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    rw [add_im, one_im, zero_add, zero_im] at hi
    exact hp.ne' hi
  rw [fromStrip, Complex.exp_log ne, div_eq_iff hd, toHalf]
  have hb := sub_ne_zero.mpr (upper_ne_real b hz).symm
  field_simp
  ring

end UniqueCFT.Diamond.Domain
end
