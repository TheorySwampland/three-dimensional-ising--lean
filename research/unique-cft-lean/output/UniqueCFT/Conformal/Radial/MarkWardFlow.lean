module

public import UniqueCFT.Analysis.Rigidity.Ward.Equation
public import UniqueCFT.Conformal.Flow
public import UniqueCFT.Conformal.Radial.ProductScale
import Mathlib.Tactic.Ring

/-! A simultaneous special conformal displacement and dilation.
The sign of the parameter gives the velocity used in the separated
Ward equation. Each mark contributes its own scalar weight. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Rigidity.Ward
open scoped Topology

variable {ι : Type*}

def turn (Y : Velocity) (t : ℝ) (x : Rigidity.Profile.Config ι) : Rigidity.Profile.Config ι :=
  fun k => specialMap (t • (-Y.b)) (Rigidity.Profile.place x k.1) k.2

def path (Y : Velocity) (x : Rigidity.Profile.Config ι) (t : ℝ) : Rigidity.Profile.Config ι :=
  (1+t*Y.a) • turn Y t x

def factor (Y : Velocity) (z : Position) (t : ℝ) :=
  ((1+t*Y.a)^3)⁻¹ * specialDenom (t • (-Y.b)) z ^ 3

@[simp] theorem denom_zero (Y : Velocity) (z : Position) :
    specialDenom ((0:ℝ) • (-Y.b)) z = 1 := by simp [specialDenom,sqLength]

@[simp] theorem motion_zero (Y : Velocity) (z : Position) :
    specialMap ((0:ℝ) • (-Y.b)) z = z := by
  rw [specialMap,denom_zero,zero_smul,smul_zero,sub_zero,inv_one,one_smul]

@[simp] theorem turn_zero (Y : Velocity) (x : Rigidity.Profile.Config ι) : turn Y 0 x = x :=
  funext fun k => congrFun (motion_zero Y (Rigidity.Profile.place x k.1)) k.2

@[simp] theorem path_zero (Y : Velocity) (x : Rigidity.Profile.Config ι) : path Y x 0 = x := by
  rw [path,zero_mul,add_zero,one_smul,turn_zero]

@[simp] theorem factor_zero (Y : Velocity) (z : Position) : factor Y z 0 = 1 := by
  rw [factor,denom_zero]
  norm_num

theorem path_scalar (Y : Velocity) :
    HasDerivAt (fun t : ℝ => 1+t*Y.a) Y.a 0 := by
  simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const Y.a).const_add 1

theorem factor_deriv (Y : Velocity) (z : Position) :
    HasDerivAt (factor Y z) ((-3 * Y.scale z) * factor Y z 0) 0 := by
  have hp : 0 < specialDenom ((0:ℝ) • (-Y.b)) z := by rw [denom_zero]; exact zero_lt_one
  apply ((((path_scalar Y).pow 3).inv (by norm_num)).mul
    ((hasDerivAt_specialDenom hp).pow 3)).congr_deriv
  simp only [factor_zero,neg_dotProduct,Velocity.scale]
  norm_num
  rw [show specialMap 0 z = z by simpa only [zero_smul] using motion_zero Y z,
    show specialDenom 0 z = 1 by simpa only [zero_smul] using denom_zero Y z]
  ring

variable [Fintype ι]

theorem factors_deriv (Y : Velocity) (x : Rigidity.Profile.Config ι) :
    HasDerivAt (fun t => ∏ j, factor Y (Rigidity.Profile.place x j) t)
      (∑ j, -3 * Y.scale (Rigidity.Profile.place x j)) 0 := by
  simpa only [factor_zero,Finset.prod_const_one,mul_one] using
    hasDerivAt_prod_of_relative Finset.univ (fun j => factor Y (Rigidity.Profile.place x j))
      (fun j => -3 * Y.scale (Rigidity.Profile.place x j)) 0 (fun _ _ => factor_deriv _ _)

theorem path_deriv (Y : Velocity) (x : Rigidity.Profile.Config ι) :
    HasDerivAt (path Y x) (Y.motion x) 0 := by
  let v := fun k : ι × Fin 3 => wardVector (-Y.b) (Rigidity.Profile.place x k.1) k.2
  have ht : HasDerivAt (fun t => turn Y t x) v 0 := by
    refine hasDerivAt_pi.mpr fun k => ?_
    have hp : 0 < specialDenom ((0:ℝ) • (-Y.b)) (Rigidity.Profile.place x k.1) := by
      rw [denom_zero]; exact zero_lt_one
    have hs := hasDerivAt_specialMap hp
    rw [motion_zero] at hs
    exact hasDerivAt_pi.mp hs k.2
  apply ((path_scalar Y).smul ht).congr_deriv
  rw [turn_zero,zero_mul,add_zero,one_smul]
  funext k
  simp only [Velocity.motion,Velocity.field,Velocity.scale,v,wardVector,neg_dotProduct,
    Rigidity.Profile.place,sqLength,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Pi.neg_apply]
  ring

end UniqueCFT.Radial.Mark
end
