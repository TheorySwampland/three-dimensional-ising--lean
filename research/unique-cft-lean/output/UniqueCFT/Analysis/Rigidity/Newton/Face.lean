module

public import UniqueCFT.Analysis.Rigidity.Newton.Scale
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Positivity

/-! Strict decrease of the angular multiplicity after the Newton
substitution. The derivative of order m is a nonzero multiple of
the angular coordinate. At zero a lower coefficient survives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Filter Set Polynomial Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (E × ℝ) × ℝ → ℝ} {a : E} {m : ℕ}

theorem jet_of_polynomial (P : ℝ[X])
    (h : ∀ u : ℝ, f ((a,0),u) = P.eval u)
    (hf : ∀ u : ℝ, AnalyticAt ℝ f ((a,0),u)) (k : ℕ) (u : ℝ) :
    jet f k ((a,0),u) = (derivative^[k] P).eval u := by
  induction k generalizing u with
  | zero => exact h u
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (vertical (analytic_jet (hf u) k)).unique
      (((derivative^[k] P).hasDerivAt u).congr_of_eventuallyEq (.of_forall ih))

namespace Data.Scale

variable {d : Data f a m} (s : d.Scale)

def factor (j : ℕ) := (0:ℝ)^s.excess j * d.c j (a,0)

def face : ℝ[X] :=
  (∑ j ∈ d.indices, C (s.factor j)*X^j) +
    C (Hadamard.coeff f (m+1) (a,0))*X^(m+1)

theorem eval_face (u : ℝ) : s.reduced ((a,0),u) = s.face.eval u := by
  simp only [face,reduced,eval_add,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    factor,s.rescale_zero,zero_pow s.p_pos.ne',Hadamard.coeff]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (mul_comm _ _)

theorem factor_nonzero : ∃ j ∈ d.indices, s.factor j ≠ 0 := by
  obtain ⟨j,hj,he⟩ := s.touch
  have h : s.excess j = 0 := by rw [excess,he,Nat.sub_self]
  exact ⟨j,hj,by rw [factor,h,pow_zero,one_mul]; exact d.unit j hj⟩

theorem face_lower {j : ℕ} (hj : j ∈ d.indices) : s.face.coeff j = s.factor j := by
  have h := d.below j hj
  rw [face,coeff_add,finsetSum_coeff,Finset.sum_eq_single_of_mem j hj]
  · rw [coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_left rfl,ite_eq_right (by omega),add_zero]
  · intro k _ hk
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem drop_at_zero : ∃ j ≤ m, jet s.reduced j ((a,0),0) ≠ 0 := by
  obtain ⟨j,hj,hn⟩ := s.factor_nonzero
  refine ⟨j,(d.below _ hj).le,?_⟩
  rw [jet_of_polynomial s.face s.eval_face s.analytic,← coeff_zero_eq_eval_zero,
    coeff_iterate_derivative,zero_add,s.face_lower hj,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr
    (not_iff_not.mpr Nat.descFactorial_eq_zero_iff_lt |>.mpr (lt_irrefl j))) hn

theorem drop_away {u : ℝ} (hu : u ≠ 0) : jet s.reduced m ((a,0),u) ≠ 0 := by
  have he : derivative^[m] (∑ j ∈ d.indices, C (s.factor j)*X^j) = 0 := by
    rw [iterate_derivative_sum]
    refine Finset.sum_eq_zero ?_
    intro j hj
    rw [iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
      Nat.descFactorial_eq_zero_iff_lt.mpr (d.below _ hj),Nat.cast_zero,map_zero,zero_mul,mul_zero]
  have hshift (p q : ℝ[X]) : derivative^[m] (p+q) =
      derivative^[m] p + derivative^[m] q := by
    simp only [← pow_apply_eq_iterate,map_add]
  rw [jet_of_polynomial s.face s.eval_face s.analytic,face,hshift,he,zero_add,
    iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,Nat.add_sub_cancel_left,
    pow_one,eval_mul,eval_mul,eval_C,eval_C,eval_X]
  exact mul_ne_zero d.centered.leading (mul_ne_zero (Nat.cast_ne_zero.mpr
    ((not_iff_not.mpr Nat.descFactorial_eq_zero_iff_lt).mpr (by omega))) hu)

theorem drop (u : ℝ) : ∃ j ≤ m, jet s.reduced j ((a,0),u) ≠ 0 := by
  rcases eq_or_ne u 0 with h|h
  · rw [h]
    exact s.drop_at_zero
  exact ⟨m,le_rfl,s.drop_away h⟩

end Data.Scale
end UniqueCFT.Rigidity.Newton
end
