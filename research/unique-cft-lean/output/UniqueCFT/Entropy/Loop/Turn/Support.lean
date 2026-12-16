module

public import UniqueCFT.Entropy.Loop.Turn.Vertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict and closed support tests in turned coordinates. The
horizontal parameter is nonnegative and height points downward. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set

variable {s t β x y θ : ℝ}

theorem support_rotate (s t θ x y : ℝ) :
    support s θ (rotation (Circle.exp (-t)) (Complex.mk (-x) (-y))) = component s t θ x y := by
  rw [component_eq,support]
  simp only [rotation_apply,Circle.coe_exp,Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,sin_neg,cos_neg,sin_add,cos_add]
  ring

theorem graph_lt_iff (h : AtAngle s t β) (hx : 0 ≤ x) (y : ℝ) :
    graph s t β x < y ↔ ∀ θ ∈ Icc 0 β, component s t θ x y < s := by
  obtain ⟨hu,ψ,hψ,he⟩ := component_graph h hx
  constructor
  · intro hy θ hθ
    apply lt_of_lt_of_le _ (hu θ hθ)
    unfold component
    linarith only [mul_lt_mul_of_pos_left hy (h.cos_add hθ)]
  intro hy
  have ha := (hy ψ hψ).trans_eq he.symm
  unfold component at ha
  apply lt_of_mul_lt_mul_left _ (h.cos_add hψ).le
  linarith only [ha]

theorem graph_le_iff (h : AtAngle s t β) (hx : 0 ≤ x) (y : ℝ) :
    graph s t β x ≤ y ↔ ∀ θ ∈ Icc 0 β, component s t θ x y ≤ s := by
  obtain ⟨hu,ψ,hψ,he⟩ := component_graph h hx
  constructor
  · intro hy θ hθ
    apply le_trans _ (hu θ hθ)
    unfold component
    linarith only [mul_le_mul_of_nonneg_left hy (h.cos_add hθ).le]
  intro hy
  have ha := (hy ψ hψ).trans_eq he.symm
  unfold component at ha
  apply le_of_mul_le_mul_left _ (h.cos_add hψ)
  linarith only [ha]

theorem mem_left (h : AtAngle s t β) (hx : 0 ≤ x) (y : ℝ) :
    rotation (Circle.exp (-t)) (Complex.mk (-x) (-y)) ∈ left s β ↔ graph s t β x < y := by
  rw [mem_left_iff_support _ _ h.beta,graph_lt_iff h hx]
  simp only [support_rotate]

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
