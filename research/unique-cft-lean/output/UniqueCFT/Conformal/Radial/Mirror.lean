module

public import UniqueCFT.Field.Coupling.Rigid
public import UniqueCFT.Geometry.Generator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Euclidean reflection with arbitrary normal, including the identity
at the zero normal. All formulas use the same dot product as inversion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def householder (y : Point 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 / sqLength y) • Matrix.vecMulVec y y

theorem householder_mulVec (y x : Point 2) :
    (householder y).mulVec x = x - (2 * (x ⬝ᵥ y) / sqLength y) • y := by
  rw [householder,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec,dotProduct_comm x y]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,op_smul_eq_mul]
  ring

theorem householder_twice (y x : Point 2) :
    (householder y).mulVec ((householder y).mulVec x) = x := by
  rw [householder_mulVec,householder_mulVec]
  by_cases hy : y = 0
  · simp [hy]
  have hp := sqLength_pos hy
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,show y ⬝ᵥ y = sqLength y by rfl,
    div_mul_cancel₀ _ hp.ne',show x ⬝ᵥ y - 2 * (x ⬝ᵥ y) = -(x ⬝ᵥ y) by ring,
    mul_neg,neg_div,neg_smul,sub_neg_eq_add,sub_add_cancel]

theorem householder_orthogonal (y : Point 2) :
    (householder y).transpose * householder y = 1 := by
  have ht : (householder y).transpose = householder y := by
    simp only [householder,Matrix.transpose_sub,Matrix.transpose_one,
      Matrix.transpose_smul,Matrix.transpose_vecMulVec]
  rw [ht,Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec,householder_twice,Matrix.one_mulVec]

def mirror (y : Point 2) : Rigid where
  Q := householder y
  orthogonal := householder_orthogonal y
  shift := 0

theorem mirror_motion (y x : Point 2) :
    (mirror y).motion x = (householder y).mulVec x := by
  rw [Rigid.motion_apply]
  exact add_zero _

theorem mirror_apply (y x : Point 2) :
    (mirror y).motion x = x - (2 * (x ⬝ᵥ y) / sqLength y) • y := by
  rw [mirror_motion,householder_mulVec]

@[simp] theorem mirror_twice (y x : Point 2) :
    (mirror y).motion ((mirror y).motion x) = x := by
  rw [mirror_motion,mirror_motion,householder_twice]

@[simp] theorem mirror_zero (y : Point 2) : (mirror y).motion 0 = 0 := by
  simp [mirror_apply]

@[simp] theorem mirror_origin (x : Point 2) : (mirror 0).motion x = x := by
  simp [mirror_apply]

theorem mirror_smul (y x : Point 2) (a : ℝ) :
    (mirror y).motion (a • x) = a • (mirror y).motion x := by
  rw [mirror_motion,mirror_motion,Matrix.mulVec_smul]

theorem mirror_sub (y x z : Point 2) :
    (mirror y).motion (x-z) = (mirror y).motion x - (mirror y).motion z := by
  rw [mirror_motion,mirror_motion,mirror_motion,Matrix.mulVec_sub]

theorem mirror_dot (y x z : Point 2) :
    (mirror y).motion x ⬝ᵥ (mirror y).motion z = x ⬝ᵥ z := by
  rw [mirror_motion,mirror_motion,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec,householder_orthogonal,Matrix.one_mulVec]

@[simp] theorem mirror_sqLength (y x : Point 2) :
    sqLength ((mirror y).motion x) = sqLength x := mirror_dot y x x

@[simp] theorem mirror_radius (y x : Point 2) : radius ((mirror y).motion x) = radius x := by
  apply (sq_eq_sq₀ (show 0 ≤ radius ((mirror y).motion x) from Real.sqrt_nonneg _)
    (show 0 ≤ radius x from Real.sqrt_nonneg _)).mp
  rw [radius_sq,radius_sq,mirror_sqLength]

theorem mirror_normal_smul (y : Point 2) {a : ℝ} (ha : a ≠ 0) :
    mirror (a • y) = mirror y := by
  have he : householder (a • y) = householder y := by
    rw [Matrix.ext_iff_mulVec]
    intro x
    rw [householder_mulVec,householder_mulVec,dotProduct_smul,smul_eq_mul,
      sqLength_smul,smul_smul]
    by_cases hy : y = 0
    · simp [hy]
    have hp := sqLength_pos hy
    congr 2
    field_simp
  unfold mirror
  simp only [he]

end UniqueCFT.Radial
end
