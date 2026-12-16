module

public import UniqueCFT.Analysis.Rigidity.Chain.TariffLength
public import UniqueCFT.Analysis.Rigidity.Chain.TariffArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On a nontrivial edge the common lower logarithmic rate pays
for its possible length increase. The fee of a repeated vertex
stays identically zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E → ℝ} {U : E → E} {β ε M : ℝ} {x y : E}

theorem fee_derivative (hβ : β ∈ Ioo (0:ℝ) 1) (he : 0 < ε) (hM : 0 < M)
    (hx : 0 < v x) (hy : 0 < v y)
    (hsx : M ≤ slope v x) (hsy : M ≤ slope v y)
    {a b : ℝ} (ha : HasDerivAt (fun t : ℝ => v (x-t • U x)) a 0)
    (hb : HasDerivAt (fun t : ℝ => v (y-t • U y)) b 0)
    (hax : a ≤ -(slope v x)/4*v x) (hby : b ≤ -(slope v y)/4*v y)
    (hd : -(β/100*min (slope v x) (slope v y))*‖y-x‖^2 ≤ ⟪y-x,U y-U x⟫) :
    ∃ c, HasDerivAt (fun t : ℝ => fee β ε v (x-t • U x) (y-t • U y)) c 0 ∧
      c ≤ -(ε*M/16)*(v x+v y)*‖y-x‖ := by
  rcases (norm_nonneg (y-x)).eq_or_lt with h|h
  · have hxy : y = x := sub_eq_zero.mp (norm_eq_zero.mp h.symm)
    subst y
    refine ⟨0,?_,by simp⟩
    simpa only [fee,sub_self,norm_zero,mul_zero] using
      (hasDerivAt_const (0:ℝ) (0:ℝ))
  let m := min (slope v x) (slope v y)
  have hm : M ≤ m := le_min hsx hsy
  have ht : a+b ≤ -(m/4)*(v x+v y) := by
    have h₁ : m*v x ≤ slope v x*v x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le
    have h₂ : m*v y ≤ slope v y*v y := mul_le_mul_of_nonneg_right (min_le_right _ _) hy.le
    linarith only [hax,hby,h₁,h₂]
  obtain ⟨d,h₁,h₂⟩ := length_derivative h hd
  have hs := add_pos hx hy
  refine ⟨_,fee_rule hs h (ha.add hb) h₁,?_⟩
  refine (fee_bound hβ he (hM.trans_le hm) hs h ht h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm he.le)
      (by norm_num))) hs.le) h.le

end UniqueCFT.Rigidity.Chain.Tariff
end
