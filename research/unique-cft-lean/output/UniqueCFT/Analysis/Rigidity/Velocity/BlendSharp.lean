module

public import UniqueCFT.Analysis.Rigidity.Velocity.BlendIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The radial derivative of a decreasing logarithmic rate loses
at most its logarithmic Lipschitz constant on the lower side.
The upper side keeps the original speed bound. The proof uses only
a comparison of lengths and the real inner product identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Blend

open scoped RealInnerProductSpace
variable {u : ℝ → ℝ} {C L : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem chord_sharp {x y : E} {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hr : |b*‖y‖-a*‖x‖| ≤ M*(‖y‖-‖x‖)) :
    ‖b • y-a • x‖ ≤ M*‖y-x‖ := by
  have hM := (abs_nonneg a).trans ha
  have hp : b*a ≤ M^2 := by
    rw [sq]
    exact (le_abs_self _).trans ((abs_mul b a).trans_le (mul_le_mul hb ha (abs_nonneg _) hM))
  have hq := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (real_inner_le_norm y x))
  have hv := sq_le_sq' (abs_le.mp hr).1 (abs_le.mp hr).2
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow, sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,
    mul_pow M,norm_sub_sq_real]
  linarith only [hq,hv]

private theorem sharp_ordered (h : Blend u C L) (hL : 0 ≤ L) {x y : E}
    (he : ‖x‖ ≤ ‖y‖) :
    Increment ((C+1-L)/2) (1-L) x y (ray u x) (ray u y) := by
  let m := (C+1-L)/2
  let M := m - (1-L)
  let a := u (Real.log ‖x‖)-m
  let b := u (Real.log ‖y‖)-m
  have hb : -(M-L) ≤ b ∧ b ≤ M := by
    unfold b M m
    constructor
    · linarith only [(h.bounds (Real.log ‖y‖)).1]
    linarith only [(h.bounds (Real.log ‖y‖)).2]
  have ha : |a| ≤ M := by
    unfold a M m
    exact abs_le.mpr ⟨by linarith only [(h.bounds (Real.log ‖x‖)).1,hL],
      by linarith only [(h.bounds (Real.log ‖x‖)).2]⟩
  have hd : 0 ≤ (a-b)*‖x‖ := by
    rcases (norm_nonneg x).eq_or_lt with hz|hz
    · rw [← hz,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (sub_le_sub
      (h.anti (Real.log_le_log hz he)) (le_refl m))) hz.le
  have hu : (a-b)*‖x‖ ≤ L*(‖y‖-‖x‖) := by
    unfold a b
    rw [sub_sub_sub_cancel_right]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
      (h.log_drop hL (norm_nonneg _) he)
  change ‖ray u y-ray u x-m • (y-x)‖ ≤ M*‖y-x‖
  rw [show ray u y-ray u x-m • (y-x) = b • y-a • x by unfold ray b a; module]
  apply chord_sharp ha (abs_le.mpr ⟨by linarith only [hb.1,hL],hb.2⟩)
  exact abs_le.mpr ⟨by linarith only [hu,mul_le_mul_of_nonneg_right hb.1 (sub_nonneg.mpr he)],
    by linarith only [hd,mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr he)]⟩

theorem sharp (h : Blend u C L) (hL : 0 ≤ L) (x y : E) :
    Increment ((C+1-L)/2) (1-L) x y (ray u x) (ray u y) := by
  rcases le_total ‖x‖ ‖y‖ with he|he
  · exact h.sharp_ordered hL he
  exact (h.sharp_ordered hL he).swap

theorem sharp_lip (h : Blend u C L) (hL : 0 ≤ L) (ht : L ≤ 1) (x y : E) :
    ‖ray u y-ray u x‖ ≤ C*‖y-x‖ := by
  have hC := (h.bounds 0).1.trans (h.bounds 0).2
  exact ((h.sharp hL x y).norm (by linarith only [hC,ht])).trans_eq (by ring)

end UniqueCFT.Rigidity.Velocity.Blend
end
