module

public import UniqueCFT.Conformal.Radial.Cubic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A rotation of angle 2a in the (i,j) plane is the product of a
reflection with normal e_j and the one with normal cos a e_j − sin a e_i. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation Real
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {i j : Fin 3}

def planeNormal (i j : Fin 3) (a : ℝ) : Point 2 :=
  cos a • axis j - sin a • axis i

def planeTurn (i j : Fin 3) (a : ℝ) (x : Point 2) : Point 2 :=
  (mirror (planeNormal i j a)).motion ((mirror (axis j)).motion x)

theorem normal_unit (h : i ≠ j) (a : ℝ) : sqLength (planeNormal i j a) = 1 := by
  simp only [planeNormal,sqLength,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,dot_axis,axis_self,axis_other h,axis_other h.symm]
  linarith only [Real.sin_sq_add_cos_sq a]

theorem mirror_dot_normal (h : i ≠ j) (a : ℝ) (x : Point 2) :
    (mirror (axis j)).motion x ⬝ᵥ planeNormal i j a = -cos a * x j - sin a * x i := by
  rw [planeNormal,dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis,
    mirror_axis,mirror_axis,ite_eq_left rfl,ite_eq_right h,smul_eq_mul,smul_eq_mul]
  ring

theorem planeTurn_i (h : i ≠ j) (a : ℝ) (x : Point 2) :
    planeTurn i j a x i = cos (2*a) * x i - sin (2*a) * x j := by
  rw [planeTurn,mirror_apply,normal_unit h,mirror_dot_normal h]
  simp only [planeNormal,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mirror_axis,ite_eq_right h,
    axis_other h.symm,axis_self,Real.cos_two_mul_eq_one_sub,Real.sin_two_mul]
  ring

theorem planeTurn_j (h : i ≠ j) (a : ℝ) (x : Point 2) :
    planeTurn i j a x j = sin (2*a) * x i + cos (2*a) * x j := by
  rw [planeTurn,mirror_apply,normal_unit h,mirror_dot_normal h]
  simp only [planeNormal,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mirror_axis,ite_true,
    axis_other h,axis_self,Real.cos_two_mul,Real.sin_two_mul]
  ring

theorem planeTurn_other {k : Fin 3} (hi : k ≠ i) (hj : k ≠ j) (a : ℝ) (x : Point 2) :
    planeTurn i j a x k = x k := by
  rw [planeTurn,mirror_apply]
  simp [planeNormal,mirror_axis,hj,axis_other hi.symm,axis_other hj.symm]

theorem planeTurn_add (h : i ≠ j) (a b : ℝ) (x : Point 2) :
    planeTurn i j (a+b) x = planeTurn i j a (planeTurn i j b x) := by
  funext k
  by_cases hi : k = i
  · subst k
    rw [planeTurn_i h,planeTurn_i h,planeTurn_i h,planeTurn_j h,mul_add,
      Real.cos_add,Real.sin_add]
    ring
  by_cases hj : k = j
  · subst k
    rw [planeTurn_j h,planeTurn_j h,planeTurn_i h,planeTurn_j h,mul_add,
      Real.cos_add,Real.sin_add]
    ring
  rw [planeTurn_other hi hj,planeTurn_other hi hj,planeTurn_other hi hj]

theorem mirror_normal_add (h : i ≠ j) (a b : ℝ) (x : Point 2) :
    (mirror (planeNormal i j b)).motion
      ((mirror (axis j)).motion ((mirror (planeNormal i j a)).motion x)) =
    (mirror (planeNormal i j (a+b))).motion x := by
  have he := planeTurn_add h b a ((mirror (axis j)).motion x)
  rw [add_comm b a] at he
  simpa only [planeTurn,mirror_twice] using he.symm

end UniqueCFT.Radial
end
