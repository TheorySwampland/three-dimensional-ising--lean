module

public import UniqueCFT.Analysis.Rigidity.Profile.ConfigMap
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A dilation plus an infinitesimal special conformal transformation
is enough for reciprocity. The first generator controls the scaling
of the annulus response. A linear combination fixing the two unit-
separated points has opposite local scales at these points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

abbrev Position := Profile.Vector

structure Velocity where
  a : ℝ
  b : Position

namespace Velocity

open Profile (Config place extend)

variable {ι : Type*}

def scale (Y : Velocity) (x : Position) : ℝ := Y.a - 2 * (Y.b ⬝ᵥ x)

def field (Y : Velocity) (x : Position) : Position :=
  Y.scale x • x + (x ⬝ᵥ x) • Y.b

def motion (Y : Velocity) (x : Config ι) : Config ι :=
  fun k => Y.field (place x k.1) k.2

def dilation : Velocity := ⟨1,0⟩

def balance (p : Position) : Velocity := ⟨1,p⟩

@[simp] theorem place_motion (Y : Velocity) (x : Config ι) (i : ι) :
    place (Y.motion x) i = Y.field (place x i) := rfl

@[simp] theorem extend_motion (Y : Velocity) (x : Config ι) (z : Position) :
    Y.motion (extend x z) = extend (Y.motion x) (Y.field z) := by
  funext k
  rcases k with ⟨_|i,k⟩ <;> rfl

@[simp] theorem field_zero (Y : Velocity) : Y.field 0 = 0 := by simp [field]

@[simp] theorem dilation_scale (x : Position) : dilation.scale x = 1 := by simp [dilation,scale]

@[simp] theorem dilation_field (x : Position) : dilation.field x = x := by simp [field,dilation,scale]

@[simp] theorem dilation_motion (x : Config ι) : dilation.motion x = x := by
  funext k
  rw [motion,dilation_field]
  rfl

@[simp] theorem balance_origin (p : Position) : (balance p).scale 0 = 1 := by
  simp [balance,scale]

theorem balance_scale {p : Position} (hp : p ⬝ᵥ p = 1) :
    (balance p).scale p = -1 := by norm_num [balance,scale,hp]

theorem balance_fixed {p : Position} (hp : p ⬝ᵥ p = 1) : (balance p).field p = 0 := by
  rw [field,balance_scale hp,hp,neg_one_smul,one_smul]
  exact neg_add_cancel p

theorem radial (Y : Velocity) (x z : Position) :
    z ⬝ᵥ (Y.field (x+z) - Y.field x) = (Y.scale x - Y.b ⬝ᵥ z) * (z ⬝ᵥ z) := by
  simp only [field,scale,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,
    add_dotProduct,dotProduct_comm x z,dotProduct_comm z Y.b]
  ring

theorem radial_scaled (Y : Velocity) (x z : Position) {ε : ℝ} (hε : ε ≠ 0) :
    z ⬝ᵥ (ε⁻¹ • (Y.field (x+ε • z) - Y.field x)) =
      (Y.scale x - ε * (Y.b ⬝ᵥ z)) * (z ⬝ᵥ z) := by
  have h := Y.radial x (ε • z)
  rw [smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul] at h
  simp only [smul_eq_mul] at h
  rw [dotProduct_smul,smul_eq_mul]
  apply mul_left_cancel₀ hε
  rw [mul_inv_cancel_left₀ hε]
  apply mul_left_cancel₀ hε
  rw [h]
  ring

def linear (Y : Velocity) (x v : Position) : Position :=
  Y.scale x • v - (2 * (Y.b ⬝ᵥ v)) • x + (2 * (x ⬝ᵥ v)) • Y.b

theorem divergence (Y : Velocity) (x : Position) :
    (∑ i : Fin 3, Y.linear x (Pi.single i 1) i) = 3 * Y.scale x := by
  have he (i : Fin 3) : Y.linear x (Pi.single i 1) i = Y.scale x := by
    simp only [linear,dotProduct_single_one,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      Pi.single_eq_same,smul_eq_mul]
    ring
  simp [he]

end Velocity
end UniqueCFT.Rigidity.Ward
end
