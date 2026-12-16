module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveSize
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveVectorTerminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moving a velocity by at most a multiple of the squared residual
preserves both terminal estimates with a uniform increase of the
additive logarithmic constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {x U V : E} {η B M C : ℝ}

theorem vector_transfer (hf : DifferentiableAt ℝ f x) (hx : ‖f x‖ ≤ 1)
    (hb : ‖fderiv ℝ f x‖ ≤ B) (hm : 0 ≤ M) (hη : 0 ≤ η)
    (hUV : ‖U-V‖ ≤ M*‖f x‖^2)
    (h₁ : (-Real.log (‖f x‖^2)-C)*‖f x‖^2 ≤ fderiv ℝ (fun y => ‖f y‖^2) x V)
    (h₂ : ‖fderiv ℝ f x V‖ ≤ C*‖f x‖^(1-η)) :
    (-Real.log (‖f x‖^2)-(C+2*B*M))*‖f x‖^2 ≤ fderiv ℝ (fun y => ‖f y‖^2) x U ∧
      ‖fderiv ℝ f x U‖ ≤ (C+2*B*M)*‖f x‖^(1-η) := by
  have hB := (norm_nonneg _).trans hb
  have hd : ‖fderiv ℝ f x U - fderiv ℝ f x V‖ ≤ B*M*‖f x‖^2 := by
    rw [←map_sub,mul_assoc]
    exact ((fderiv ℝ f x).le_of_opNorm_le hb _).trans (mul_le_mul_of_nonneg_left hUV hB)
  constructor
  · have he := (abs_real_inner_le_norm (f x) _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hd)
    rw [inner_sub_right] at he
    rw [hf.hasFDerivAt.norm_sq.fderiv,two_smul] at h₁ ⊢
    change _ ≤ ⟪f x,fderiv ℝ f x V⟫ + ⟪f x,fderiv ℝ f x V⟫ at h₁
    change _ ≤ ⟪f x,fderiv ℝ f x U⟫ + ⟪f x,fderiv ℝ f x U⟫
    linarith only [h₁,(abs_le.mp he).1]
  have hp : ‖f x‖^2 ≤ ‖f x‖^(1-η) :=
    (show ‖f x‖^2 ≤ ‖f x‖ by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) hx).trans (Real.self_le_rpow_of_le_one
      (norm_nonneg _) hx (sub_le_self 1 hη))
  have he := mul_le_mul_of_nonneg_left hp (mul_nonneg hB hm)
  linarith only [h₂,(norm_sub_norm_le _ _).trans hd,he,
    mul_nonneg (mul_nonneg hB hm) (sq_nonneg ‖f x‖)]

end UniqueCFT.Rigidity.Velocity.Grove
end
