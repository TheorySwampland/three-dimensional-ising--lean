module

public import UniqueCFT.Entropy.Loop.Turn.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The height label on the original circular shoulder gives an
actual boundary point on the positive half of the rotated graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set

variable {s t β y θ : ℝ}

private theorem point_coordinates (s β y : ℝ) :
    (point s β y).re = abscissa s β y ∧ (point s β y).im = y := by
  simp [point]

theorem point_excluded (s β y : ℝ) : -point s β y ∉ left s β := by
  simp only [left,mem_ofPred_eq,Complex.neg_im,Complex.neg_re,
    (point_coordinates s β y).1,(point_coordinates s β y).2,neg_neg,lt_self_iff_false,
    and_false,not_false_eq_true]

theorem point_support (h : AtAngle s t β) (hy : 0 < y) (hθ : θ ∈ Icc 0 β) :
    support s θ (-point s β y) ≤ s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hw : -point s β y + ε ∈ left s β := by
    simp only [left,mem_ofPred_eq,Complex.add_im,Complex.add_re,Complex.neg_im,Complex.neg_re,
      (point_coordinates s β y).1,(point_coordinates s β y).2,Complex.ofReal_im,
      Complex.ofReal_re,add_zero,neg_neg]
    exact ⟨neg_lt_zero.mpr hy,lt_add_of_pos_right _ hε⟩
  have hh := (mem_left_iff_support _ _ h.beta).mp hw θ hθ
  simp only [support,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im] at hh ⊢
  linarith only [hh,mul_le_of_le_one_left hε.le (sin_le_one θ)]

theorem arm_re_pos (h : AtAngle s t β) (hy : 0 < y) :
    0 < (arm s t β y).re := by
  have hp := point_excluded s β y
  rw [mem_left_iff_support _ _ h.beta] at hp
  push Not at hp
  obtain ⟨θ,hθ,he⟩ := hp
  have hc : 0 < cos t := by
    simpa only [add_zero] using h.cos_add (left_mem_Icc.mpr h.beta.1.le)
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans h.beta.2.le)
  have hu := mul_pos hy (h.cos_add hθ)
  have hv := mul_nonneg (mul_pos h.1 hc).le (sub_nonneg.mpr (cos_le_one θ))
  apply pos_of_mul_pos_left _ hs
  simp only [arm,rotation_apply,Circle.coe_exp,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rw [(point_coordinates _ _ _).2]
  rw [cos_add] at hu
  simp only [support,Complex.neg_im,Complex.neg_re,(point_coordinates s β y).2] at he
  linarith only [hu,hv,mul_le_mul_of_nonneg_left he hc.le]

theorem arm_rotate (s t β y : ℝ) :
    rotation (Circle.exp (-t)) (Complex.mk (-(arm s t β y).re) (-(arm s t β y).im)) =
      -point s β y := by
  rw [show Complex.mk (-(arm s t β y).re) (-(arm s t β y).im) = -arm s t β y by rfl,
    map_neg,arm,rotation_apply,rotation_apply,← mul_assoc,← Circle.coe_mul,
    ← Circle.exp_add,neg_add_cancel,Circle.exp_zero,Circle.coe_one,one_mul]

theorem arm_im (h : AtAngle s t β) (hy : 0 < y) :
    (arm s t β y).im = graph s t β (arm s t β y).re := by
  have hx := (arm_re_pos h hy).le
  apply le_antisymm
  · rw [← not_lt,← mem_left h hx,arm_rotate]
    exact point_excluded _ _ _
  rw [graph_le_iff h hx]
  intro θ hθ
  rw [← support_rotate,arm_rotate]
  exact point_support h hy hθ

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
