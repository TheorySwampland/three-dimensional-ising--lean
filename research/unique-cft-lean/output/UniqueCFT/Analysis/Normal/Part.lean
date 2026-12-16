module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Extending a real-linear map to a complex-linear map by
subtracting the imaginary-direction values. On directions with
zero imaginary variation this leaves the original map unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Complex

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

private theorem scalar (x : E) (a : ℝ) : (a:ℂ) • x = a • x :=
  algebraMap_smul ℂ a x

theorem linear_I (g : E →L[ℝ] F) (h : ∀ x, g (I • x) = I • g x)
    (z : ℂ) (x : E) : g (z • x) = z • g x := by
  conv_lhs => rw [← re_add_im z]
  conv_rhs => rw [← re_add_im z]
  rw [add_smul,mul_smul,scalar,scalar,map_add,map_smul,map_smul,h,
    add_smul,mul_smul,scalar,scalar]

def complexPart (g : E →L[ℝ] F) : E →L[ℂ] F := by
  let J : E →L[ℝ] E := (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  let H := g - I • g.comp J
  have he (x : E) : H x = g x - I • g (I • x) := rfl
  have hi (x : E) : H (I • x) = I • H x := by
    rw [he,he,smul_sub,smul_smul,smul_smul,I_mul_I,neg_one_smul,neg_one_smul,map_neg,smul_neg]
    abel
  exact { toFun := H, map_add' := H.map_add, map_smul' := linear_I H hi, cont := H.continuous }

theorem complexPart_apply (g : E →L[ℝ] F) (x : E) :
    complexPart g x = g x - I • g (I • x) := rfl

theorem complexPart_norm (g : E →L[ℝ] F) : ‖complexPart g‖ ≤ 2 * ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two (norm_nonneg _))
  intro x
  rw [complexPart_apply,two_mul,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (g.le_opNorm x) ?_)
  rw [norm_smul,norm_I,one_mul]
  exact (g.le_opNorm (I • x)).trans_eq (by rw [norm_smul,norm_I,one_mul])

theorem complexPart_add (g h : E →L[ℝ] F) :
    complexPart (g+h) = complexPart g + complexPart h := by
  ext x
  simp only [complexPart_apply,add_apply,smul_add,add_sub_add_comm]

theorem complexPart_smul (c : ℝ) (g : E →L[ℝ] F) :
    complexPart (c • g) = c • complexPart g := by
  ext x
  simp only [complexPart_apply,smul_apply,smul_sub,smul_comm I c]

end UniqueCFT.NormalFamily
end
