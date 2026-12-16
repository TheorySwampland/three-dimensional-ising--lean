module

public import UniqueCFT.Lattice.Report.Arc.Normalizer
import Mathlib.Tactic.Ring

/-! Covariance as a linear functional of the inserted score. No
order or topology on the coefficient algebra is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {I : Type} [Fintype I]

def covariance (w f : I → B) : (I → B) →ₗ[B] B where
  toFun g := ∑ i, (w i * (f i - ∑ j, w j * f j)) * g i
  map_add' g h := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Algebra ℝ B] in
theorem covariance_apply (w f g : I → B) :
    covariance w f g =
      (∑ i, w i * (f i * g i)) - (∑ i, w i * f i) * ∑ i, w i * g i := by
  change ∑ i, (w i * (f i - ∑ j, w j * f j)) * g i = _
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Algebra ℝ B] in
theorem covariance_const {w : I → B} (hw : ∑ i, w i = 1) (f : I → B) (c : B) :
    covariance w f (fun _ => c) = 0 := by
  simp only [covariance_apply,←mul_assoc,←Finset.sum_mul,hw,one_mul,sub_self]

theorem Differential.dot_covariance (D : Differential A B) (w f : I → A) (V : I → B)
    (hw : ∀ i, D.dot (w i) = D.project (w i) * (V i - ∑ j, D.project (w j) * V j)) :
    D.dot (∑ i, w i * f i) - (∑ i, D.project (w i) * D.dot (f i)) =
      covariance (fun i => D.project (w i)) (fun i => D.project (f i)) V := by
  rw [D.dot_average f V hw,add_sub_cancel_left,covariance_apply]

end UniqueCFT.Report.Arc
end
