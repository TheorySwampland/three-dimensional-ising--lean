module

public import UniqueCFT.Lattice.Report.Arc.Exponential
import Mathlib.Tactic.Ring

/-! Normalized finite weights over real local algebras. Differentiation
uses only the product rule, so the same identity applies to every
finite truncation and every nilpotence order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {I : Type} [Fintype I] {w : I → A} {N : A}

theorem project_inverse (π : A →ₐ[ℝ] B) {x y : A} {u v : B}
    (h : x * y = 1) (h' : u * v = 1) (he : π y = v) : π x = u := by
  have hp := congrArg π h
  rw [map_mul,map_one,he] at hp
  calc
    π x = π x * (u*v) := by rw [h',mul_one]
    _ = u * (π x * v) := mul_left_comm _ _ _
    _ = u := by rw [hp,mul_one]

namespace Differential

variable (D : Differential A B)

theorem dot_inverse {x y : A} (h : x*y = 1) :
    D.dot x = -(D.project x)^2 * D.dot y := by
  have hp := congrArg D.project h
  rw [map_mul,map_one] at hp
  have hd := congrArg D.dot h
  rw [D.leibniz,D.dot_one] at hd
  calc
    D.dot x = (D.dot x * D.project y) * D.project x := by
      rw [mul_assoc,mul_comm (D.project y),hp,mul_one]
    _ = _ := by rw [eq_neg_of_add_eq_zero_left hd]; ring

theorem dot_normalized (h : N * (∑ i, w i) = 1)
    (V : I → B) (hw : ∀ i, D.dot (w i) = D.project (w i) * V i) (i : I) :
    D.dot (N * w i) = D.project (N * w i) *
      (V i - ∑ j, D.project (N * w j) * V j) := by
  have he : (∑ j, D.project (N * w j) * V j) = D.project N * D.dot (∑ j, w j) := by
    rw [map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul,hw,mul_assoc]
  rw [he,D.leibniz,D.dot_inverse h,hw,map_mul]
  ring

theorem dot_average (f : I → A) (V : I → B)
    (hw : ∀ i, D.dot (w i) = D.project (w i) * (V i - ∑ j, D.project (w j) * V j)) :
    D.dot (∑ i, w i * f i) =
      (∑ i, D.project (w i) * D.dot (f i)) +
      ((∑ i, D.project (w i) * (D.project (f i) * V i)) -
        (∑ i, D.project (w i) * D.project (f i)) * ∑ j, D.project (w j) * V j) := by
  rw [map_sum,Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.leibniz,hw]
  ring

theorem dot_product {J : Type} (S : Finset J) (p : J → A)
    (V : J → B) (hp : ∀ i, D.dot (p i) = D.project (p i) * V i) :
    D.dot (∏ i ∈ S, p i) = D.project (∏ i ∈ S, p i) * ∑ i ∈ S, V i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,D.leibniz,hp,ih,map_mul]
    ring

end Differential

end UniqueCFT.Report.Arc
end
