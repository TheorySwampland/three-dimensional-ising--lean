module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleMoment
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Convert separate affine inequalities at the sample points into
one inequality at their barycenter. Dependence on the sample size is
absent from both the error and the range of possible rates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Blend

open Set Finset

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ → ℝ} {C L ε a k l s : ℝ} {x y v : E} {g : E →L[ℝ] ℝ}

theorem shift_rate (h : a ≤ g (v + k • (y-x)) + ‖g‖*(ε*‖y-x‖)) (l : ℝ) :
    a ≤ g (v + l • (y-x)) + ‖g‖*(|k-l| * ‖y-x‖ + ε*‖y-x‖) := by
  have he := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    (g.le_opNorm ((k-l) • (y-x))))
  rw [norm_smul,Real.norm_eq_abs,
    show (k-l) • (y-x) = (v+k • (y-x))-(v+l • (y-x)) by module,map_sub] at he
  linarith only [h,he]

variable [Fintype ι] {p : ι → ℝ}

theorem mean_linear (ht : ∑ i, p i = 1) (x v : ι → E) (y : E) (k : ℝ)
    (g : E →L[ℝ] ℝ) :
    ∑ i, p i*g (v i+k • (y-x i)) =
      g ((∑ i, p i • v i) + k • (y-∑ i, p i • x i)) := by
  have he (i : ι) : p i • (v i+k • (y-x i)) =
      p i • v i + k • (p i • y-p i • x i) := by module
  simp_rw [← smul_eq_mul,← map_smul,he]
  rw [← map_sum,sum_add_distrib,← smul_sum,sum_sub_distrib,← sum_smul,ht,one_smul]

theorem mean_rate (h : Blend u C L) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) {x v : ι → E}
    (hs : 0 ≤ s) (he : ∑ i, p i*‖y-x i‖^2 = s^2)
    (ha : ∀ i, a ≤ g (v i+ray u (y-x i)) + ‖g‖*(ε*‖y-x i‖)) :
    a ≤ g ((∑ i, p i • v i) + u (Real.log s) • (y-∑ i, p i • x i)) +
      ‖g‖*((2*L+ε)*s) := by
  let d i := ‖y-x i‖
  let m i := |u (Real.log (d i))-u (Real.log s)| * d i
  have hm : ∑ i, p i*m i ≤ 2*L*s := h.spread hL hp ht (fun i => norm_nonneg _) hs he
  have hd : ∑ i, p i*d i ≤ s := first_moment hp ht hs he
  have hi : ∑ i, p i*(m i+ε*d i) ≤ (2*L+ε)*s := by
    simp only [mul_add,sum_add_distrib]
    simp_rw [mul_left_comm (p _) ε]
    rw [← mul_sum]
    linarith only [hm,mul_le_mul_of_nonneg_left hd hε]
  rw [← mean_linear ht]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) _)
  rw [mul_sum,← sum_add_distrib]
  calc
    a = ∑ i, p i*a := by rw [← sum_mul,ht,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have hu := shift_rate (k := u (Real.log (d i))) (ha i) (u (Real.log s))
      rw [mul_left_comm ‖g‖,← mul_add]
      exact mul_le_mul_of_nonneg_left hu (hp i)

end UniqueCFT.Rigidity.Velocity.Blend
end
