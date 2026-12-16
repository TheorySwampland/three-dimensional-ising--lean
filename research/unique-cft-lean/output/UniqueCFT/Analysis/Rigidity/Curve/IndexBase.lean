module

public import UniqueCFT.Analysis.Rigidity.Curve.Side
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! Twice the Cauchy index, with the denominator written first.
A root contributes the jump of the product sign precisely when
the denominator vanishes to higher order than the numerator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType
open scoped Classical

def pole (p q : ℝ[X]) (x : ℝ) := q ≠ 0 ∧ q.rootMultiplicity x < p.rootMultiplicity x

def charge (p q : ℝ[X]) (x : ℝ) : ℝ := if pole p q x then jump (p*q) x else 0

def index (p q : ℝ[X]) : ℝ := ∑ x ∈ p.roots.toFinset, charge p q x

theorem index_zero (p : ℝ[X]) : index p 0 = 0 := by
  simp [index,charge,pole]

theorem zero_index (p : ℝ[X]) : index 0 p = 0 := by
  simp [index]

variable {p q : ℝ[X]} {x : ℝ}

theorem comp_reflect_ne (hp : p ≠ 0) : p.comp (-X) ≠ 0 := by
  intro he
  exact hp (by rw [← comp_neg_X_comp_neg_X p,he,zero_comp])

theorem left_mul (x : ℝ) (p q : ℝ[X]) :
    signLeft x (p*q) = signLeft x p * signLeft x q := by
  rw [signLeft,mul_comp,signRight_mul]
  rfl

theorem left_nonroot (h : p.eval x ≠ 0) : signLeft x p = sign (p.eval x) := by
  have he : (p.comp (-X)).eval (-x) = p.eval x := by rw [eval_comp,eval_neg,eval_X,neg_neg]
  rw [signLeft,signRight_of_eval_ne_zero (he.trans_ne h),he]

theorem index_C (p q : ℝ[X]) (c : ℝ) : index p (C c * q) = (sign c : ℝ) * index p q := by
  rcases eq_or_ne c 0 with rfl|hc
  · simp [index_zero]
  rw [index,index,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : pole p (C c * q) x ↔ pole p q x := by
    rw [pole,pole,rootMultiplicity_C_mul hc,mul_ne_zero_iff]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨C_ne_zero.mpr hc,h.1⟩,h.2⟩⟩
  simp only [charge,he]
  split
  · rw [mul_left_comm p,jump,jump,signRight_mul,left_mul,signRight_C,
      left_nonroot (show (C c).eval x ≠ 0 by simpa using hc),eval_C,coe_mul,coe_mul,mul_sub]
  rw [mul_zero]

end UniqueCFT.Rigidity.Curve
end
