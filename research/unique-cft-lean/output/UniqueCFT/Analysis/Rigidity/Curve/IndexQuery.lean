module

public import UniqueCFT.Analysis.Rigidity.Curve.IndexBase
import Mathlib.Tactic.Ring

/-! At a real root the logarithmic derivative has positive residue,
even for repeated roots. A test factor vanishing at that root removes
the pole. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType
open scoped Classical

variable {x : ℝ} {p : ℝ[X]}

theorem left_derivative_mul (hp : p ≠ 0) (hx : p.eval x = 0) :
    signLeft x (derivative p * p) = -1 := by
  have he : (p.comp (-X)).eval (-x) = 0 := by rw [eval_comp,eval_neg,eval_X,neg_neg,hx]
  have hh := signRight_derivative_mul (comp_reflect_ne hp) he
  rw [derivative_comp,derivative_neg,derivative_X,neg_one_mul,neg_mul,signRight_neg] at hh
  rw [signLeft,mul_comp]
  exact neg_eq_iff_eq_neg.mp hh

theorem pole_derivative (hp : p ≠ 0) (hx : p.eval x = 0) (q : ℝ[X]) :
    pole p (derivative p*q) x ↔ q.eval x ≠ 0 := by
  have hn : derivative p ≠ 0 := by
    intro h
    have he := signRight_derivative_mul hp hx
    rw [h,zero_mul,signRight_zero] at he
    exact zero_ne_one he
  have hr := (rootMultiplicity_pos hp).mpr (show p.IsRoot x from hx)
  have hd := derivative_rootMultiplicity_of_root (show p.IsRoot x from hx)
  rcases eq_or_ne q 0 with rfl|hq
  · simp [pole]
  have hm := mul_ne_zero hn hq
  rw [pole,and_iff_right hm,rootMultiplicity_mul hm,hd]
  by_cases ht : q.eval x = 0
  · have hq' := (rootMultiplicity_pos hq).mpr (show q.IsRoot x from ht)
    exact iff_of_false (by omega) (fun h => h ht)
  rw [rootMultiplicity_eq_zero (show ¬q.IsRoot x from ht)]
  exact iff_of_true (by omega) ht

theorem derivative_charge (hp : p ≠ 0) (hx : p.eval x = 0) (q : ℝ[X]) :
    charge p (derivative p*q) x = 2*(sign (q.eval x) : ℝ) := by
  simp only [charge,pole_derivative hp hx]
  by_cases hq : q.eval x = 0
  · simp [hq]
  rw [ite_eq_left hq,mul_left_comm p,← mul_assoc,jump,signRight_mul,left_mul,
    signRight_derivative_mul hp hx,left_derivative_mul hp hx,
    signRight_of_eval_ne_zero hq,left_nonroot hq,coe_mul,coe_mul,coe_one,coe_neg_one]
  ring

theorem index_query (p q : ℝ[X]) :
    index p (derivative p*q) = 2 * ∑ x ∈ p.roots.toFinset, (sign (q.eval x):ℝ) := by
  rw [index,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hp,hx⟩ := mem_roots'.mp (Multiset.mem_toFinset.mp hx)
  exact derivative_charge hp hx q

end UniqueCFT.Rigidity.Curve
end
