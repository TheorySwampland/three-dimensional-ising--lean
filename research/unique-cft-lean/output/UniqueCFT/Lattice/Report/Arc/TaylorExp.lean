module

public import UniqueCFT.Lattice.Report.Arc.TaylorLinear
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-! The Taylor evaluation of an exponential of a linear form is its
ordinary exponential at the residue times the nilpotent exponential
of the remaining increment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null
open scoped TensorProduct Classical

variable {A E : Type} [CommRing A] [Algebra ℝ A]

namespace Jet

theorem exp_step (a : A) (b : ℝ) (n : ℕ) :
    ((n:ℝ)+1) • (b • (((n+1).factorial:ℝ)⁻¹ • a^(n+1))) =
    a * (b • ((n.factorial:ℝ)⁻¹ • a^n)) := by
  rw [mul_smul_comm,mul_smul_comm,← pow_succ',smul_comm ((n:ℝ)+1) b,
    smul_smul ((n:ℝ)+1),Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have he : ((n:ℝ)+1) * (((n:ℝ)+1) * n.factorial)⁻¹ = (n.factorial:ℝ)⁻¹ := by
    field_simp
  rw [he]

variable [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Base A) (q : A ⊗[ℝ] E) {f : E → ℝ}

theorem scale (c : ℝ) (n : ℕ) (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q)) :
    coeff B q (fun x => c • f x) n = c • coeff B q f n := by
  rw [coeff,coeff,iteratedFDeriv_const_smul_apply' hf.contDiffAt]
  simp only [smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,mul_div_assoc]

theorem diff_exp (F : E →L[ℝ] ℝ) (i : Slots A) :
    diff q i (fun x => Real.exp (F x)) =
      fun x => F (directions q i) • Real.exp (F x) := by
  funext x
  rw [diff,fderiv_exp F.differentiableAt,F.hasFDerivAt.fderiv,
    smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem exp_coeff (F : E →L[ℝ] ℝ) (n : ℕ) :
    coeff B q (fun x => Real.exp (F x)) n =
      Real.exp (F (coefficient B.residue.toLinearMap q)) • ((n.factorial:ℝ)⁻¹ •
        (TensorProduct.rid ℝ A (F.toLinearMap.lTensor A q) -
          algebraMap ℝ A (F (coefficient B.residue.toLinearMap q)))^n) := by
  induction n with
  | zero =>
    simp only [zero,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,
      Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    have ha : AnalyticAt ℝ (fun x => Real.exp (F x)) (coefficient B.residue.toLinearMap q) :=
      (F.analyticAt _).rexp
    apply smul_right_injective A (show (n:ℝ)+1 ≠ 0 by positivity)
    dsimp only
    rw [step B q n ha,exp_step,← ih,← linear_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diff_exp,scale B q _ _ ha,smul_mul_assoc,mul_smul_comm]

end Jet

theorem taylor_exp [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Base A) (q : A ⊗[ℝ] E) (F : E →L[ℝ] ℝ) :
    taylor B q (fun x => Real.exp (F x)) =
      Real.exp (F (coefficient B.residue.toLinearMap q)) • finiteExp B.order
        (TensorProduct.rid ℝ A (F.toLinearMap.lTensor A q) -
          algebraMap ℝ A (F (coefficient B.residue.toLinearMap q))) := by
  simp only [Jet.expansion,Jet.exp_coeff,finiteExp,Finset.smul_sum]

end UniqueCFT.Report.Arc
end
