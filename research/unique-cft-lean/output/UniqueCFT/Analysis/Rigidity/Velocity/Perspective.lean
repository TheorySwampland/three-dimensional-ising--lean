module

public import UniqueCFT.Analysis.Rigidity.Velocity.Project
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A projection allowing the affine slope to vary. At a point x
minimize the squared residual divided by the excess of the slope
over a fixed lower bound. The two first order inequalities combine
with the input increment by an exact square identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Perspective

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem balance (d v r s : E) (a b l : ℝ) :
    l*(a-l)*(b-l)*(2*a*b*⟪v,d⟫-(a+b-l)*‖v‖^2) =
      a*b*(a-l)*(b-l)*(2*l*⟪v+s-r,d⟫-‖v+s-r‖^2) -
      l*a*(b-l)*(2*(a-l)*⟪r,v-b • d⟫ + (b-a)*‖r‖^2) -
      l*b*(a-l)*(2*(b-l)*⟪s,a • d-v⟫ + (a-b)*‖s‖^2) +
      ‖(b*(a-l)) • s - (a*(b-l)) • r + ((a-l)*(b-l)) • v‖^2 := by
  simp only [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    inner_sub_left,inner_sub_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm s v,real_inner_comm r v]
  ring

variable {a b l M : ℝ} {d e v r s : E}

theorem estimate (hl : 0 < l) (ha : l < a) (hb : l < b)
    (he : e = v+s-r) (hu : ‖e‖^2 ≤ 2*l*⟪e,d⟫)
    (hr : 2*(a-l)*⟪r,v-b • d⟫ + (b-a)*‖r‖^2 ≤ 0)
    (hs : 2*(b-l)*⟪s,a • d-v⟫ + (a-b)*‖s‖^2 ≤ 0) :
    (a+b-l)*‖v‖^2 ≤ 2*a*b*⟪v,d⟫ := by
  have hp := sub_pos.mpr ha
  have hq := sub_pos.mpr hb
  have ha' := hl.trans ha
  have hb' := hl.trans hb
  apply sub_nonneg.mp
  refine nonneg_of_mul_nonneg_right ?_ (by positivity : 0 < l*(a-l)*(b-l))
  rw [balance d v r s a b l,← he]
  have h₁ := mul_nonneg (by positivity : 0 ≤ a*b*(a-l)*(b-l)) (sub_nonneg.mpr hu)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ l*a*(b-l)) hr
  have h₃ := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ l*b*(a-l)) hs
  exact add_nonneg (sub_nonneg.mpr (h₃.trans (sub_nonneg.mpr (h₂.trans h₁)))) (sq_nonneg _)

def next (l M : ℝ) := M^2/(2*M-l)

theorem next_gap (hl : 0 < l) (hM : l < M) :
    next l M = l+(M-l)^2/(2*M-l) := by
  have hp : 0 < 2*M-l := by linarith only [hl,hM]
  rw [next,div_eq_iff hp.ne',add_mul,div_mul_cancel₀ _ hp.ne']
  ring

theorem next_lt (hl : 0 < l) (hM : l < M) : next l M < M := by
  have hp : 0 < 2*M-l := by linarith only [hl,hM]
  rw [next,div_lt_iff₀ hp]
  linarith only [mul_lt_mul_of_pos_left hM (hl.trans hM)]

theorem quotient_le (hl : 0 < l) (ha : l < a) (hb : l < b)
    (ha' : a ≤ M) (hb' : b ≤ M) :
    a*b/(a+b-l) ≤ next l M := by
  have hm := ha.trans_le ha'
  have hp : 0 < 2*M-l := by linarith only [hl,hm]
  have hx : 0 < a+b-l := by linarith only [hl,ha,hb]
  have hy : 0 < M+b-l := by linarith only [hl,hm,hb]
  calc
    _ ≤ M*b/(M+b-l) := by
      rw [div_le_div_iff₀ hx hy]
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') (hl.trans hb).le)
        (sub_nonneg.mpr hb.le)]
    _ ≤ next l M := by
      rw [next,div_le_div_iff₀ hy hp]
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hb') (hl.trans hm).le)
        (sub_nonneg.mpr hm.le)]

theorem uniform (hl : 0 < l) (ha : l < a) (hb : l < b)
    (ha' : a ≤ M) (hb' : b ≤ M)
    (h : (a+b-l)*‖v‖^2 ≤ 2*a*b*⟪v,d⟫) :
    ‖v‖^2 ≤ 2*next l M*⟪v,d⟫ := by
  have hp : 0 < a+b-l := by linarith only [hl,ha,hb]
  have ha'' := hl.trans ha
  have hb'' := hl.trans hb
  have hh : 0 ≤ ⟪v,d⟫ := nonneg_of_mul_nonneg_right
    ((mul_nonneg hp.le (sq_nonneg _)).trans h) (by positivity)
  calc
    _ ≤ 2*(a*b/(a+b-l))*⟪v,d⟫ := by
      rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (a+b-l),← mul_assoc]
      exact h
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (quotient_le hl ha hb ha' hb') zero_le_two) hh

end UniqueCFT.Rigidity.Velocity.Perspective
end
