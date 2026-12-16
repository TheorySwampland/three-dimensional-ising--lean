module

public import UniqueCFT.Lattice.Report.Null.Evaluation
import Mathlib.Tactic.Ring

/-! Differentiating a finite arc lowers its order by one. Projection
and differentiation therefore take values in the same target algebra,
which may have strictly smaller nilpotence order than the source. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null
open scoped TensorProduct

structure Differential (A B : Type) [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] where
  project : A →ₐ[ℝ] B
  dot : A →ₗ[ℝ] B
  leibniz : ∀ x y, dot (x*y) = dot x * project y + project x * dot y

namespace Differential

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (D : Differential A B)

@[simp] theorem dot_one : D.dot 1 = 0 := by
  have h := D.leibniz 1 1
  rw [one_mul,map_one D.project,mul_one,one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[simp] theorem dot_real (r : ℝ) : D.dot (algebraMap ℝ A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,dot_one,smul_zero]

theorem dot_pow_succ (x : A) (k : ℕ) :
    D.dot (x^(k+1)) = ((k:ℝ)+1) • (D.project x ^ k * D.dot x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,D.leibniz,ih,map_pow,Nat.cast_succ,add_smul ((k:ℝ)+1),
      one_smul,pow_succ,smul_mul_assoc]
    rw [mul_right_comm (D.project x ^ k)]

theorem eval_tensor {Y : Type} (l : A →ₗ[ℝ] B) (x : Site → Y)
    (f : A ⊗[ℝ] ↥(localized Y)) :
    eval x (l.rTensor ↥(localized Y) f) = l (eval x f) := by
  induction f using TensorProduct.inductionOn with
  | tmul c f => simp only [LinearMap.rTensor_tmul,eval_tmul,map_smul]
  | add f g hf hg => simp only [map_add,hf,hg]

end Differential
end UniqueCFT.Report.Arc
end
