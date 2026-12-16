module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common level estimate survives convex interpolation. If
the two arguments select distinct levels, the two distance errors
can be charged together against the larger of their parameter values. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {U : ℕ → E → E} {N i : ℕ} {q R δ ε s t a : ℝ}
    {x y u v u' v' : E}

theorem Tower.edge (ht : Tower S N q R δ U (i+1))
    (hm : ∀ j ≤ i+1, -(ε/2)*(-Real.log s) ≤ lowerAt N q R δ j)
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ Icc (0:ℝ) 1) :
    -(ε/2)*(-Real.log s)*‖y-x‖^2 ≤
      ⟪y-x,interpolate a (U i y) (U (i+1) y)-interpolate a (U i x) (U (i+1) x)⟫ := by
  have hb (j) (hj : j ≤ i+1) :
      -(ε/2)*(-Real.log s)*‖y-x‖^2 ≤ ⟪y-x,U j y-U j x⟫ :=
    (mul_le_mul_of_nonneg_right (hm j hj) (sq_nonneg _)).trans
      (ht.incr j hj x hx y hy).inner
  rw [interpolate,interpolate,add_sub_add_comm,← smul_sub,← smul_sub,
    inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left (hb i (Nat.le_succ _)) (sub_nonneg.mpr ha.2),
    mul_le_mul_of_nonneg_left (hb _ le_rfl) ha.1]

theorem compare_edge (hq : q < 1) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hs : s ∈ Ioc (0:ℝ) R) (ht : t ∈ Ioc (0:ℝ) R)
    (hb : 2*δ/(1-q) ≤ ε/2*(-Real.log R))
    (hd : |t-s| ≤ ‖y-x‖)
    (hm : -(ε/2)*(-Real.log (max s t))*‖y-x‖^2 ≤ ⟪y-x,v-u⟫)
    (hu : ‖u'-u‖ ≤ 2*δ/(1-q)*|s-max s t|)
    (hv : ‖v'-v‖ ≤ 2*δ/(1-q)*|t-max s t|) :
    -ε*min (-Real.log s) (-Real.log t)*‖y-x‖^2 ≤ ⟪y-x,v'-u'⟫ := by
  have hlog : min (-Real.log s) (-Real.log t) = -Real.log (max s t) := by
    rcases le_total s t with h|h
    · rw [max_eq_right h,min_eq_right (neg_le_neg (Real.log_le_log hs.1 h))]
    rw [max_eq_left h,min_eq_left (neg_le_neg (Real.log_le_log ht.1 h))]
  rw [hlog]
  have hsum : |t-max s t| + |s-max s t| = |t-s| := by
    rcases le_total s t with h|h
    · rw [max_eq_right h,sub_self,abs_zero,zero_add,abs_sub_comm]
    rw [max_eq_left h,sub_self,abs_zero,add_zero]
  have he : ‖(v'-u')-(v-u)‖ ≤ 2*δ/(1-q)*‖y-x‖ := by
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add hv hu).trans ?_)
    rw [← mul_add,hsum]
    exact mul_le_mul_of_nonneg_left hd (div_nonneg (by positivity) (sub_nonneg.mpr hq.le))
  have hm' : 2*δ/(1-q) ≤ ε/2*(-Real.log (max s t)) :=
    hb.trans (mul_le_mul_of_nonneg_left (neg_le_neg
      (Real.log_le_log (lt_max_of_lt_left hs.1) (max_le hs.2 ht.2))) (by positivity))
  have hl := (abs_real_inner_le_norm (y-x) _).trans (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right hm' (norm_nonneg _))) (norm_nonneg _))
  rw [inner_sub_right] at hl
  linarith only [hm,(abs_le.mp hl).1]

end UniqueCFT.Rigidity.Velocity.Pass
end
