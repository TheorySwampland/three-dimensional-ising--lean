module

public import UniqueCFT.Lattice.Report.Spatial.CubeAxes
public import UniqueCFT.Conformal.Radial.Cubic
import Mathlib.Tactic.Ring

/-! Identify the six generating signed permutations with the
Householder motions defining cubic invariance in the radial space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Cube

open QFTInfra.Foundation QFTModel.Ising3D Coupling _root_.UniqueCFT.Radial
open QFTModel.Ising3D.QuantumFieldTheory

local notation "e₀" => _root_.UniqueCFT.Radial.axis

theorem mirror_exchange (i j : Fin 3) (x : Point 2) (k : Fin 3) :
    (mirror (e₀ j - e₀ i)).motion x k = x (Equiv.swap i j k) := by
  by_cases h : i = j
  · subst i
    simp
  have he : sqLength (e₀ j - e₀ i) = 2 := by
    change (e₀ j - e₀ i) ⬝ᵥ (e₀ j - e₀ i) = 2
    rw [dotProduct_sub,dot_axis,dot_axis,Pi.sub_apply,Pi.sub_apply,axis_self,axis_self,
      axis_other h,axis_other (Ne.symm h)]
    norm_num
  rw [mirror_apply,he,dotProduct_sub,dot_axis,dot_axis,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Pi.sub_apply]
  by_cases hi : k = i
  · subst k
    rw [Equiv.swap_apply_left,axis_self,axis_other (Ne.symm h)]
    ring
  by_cases hj : k = j
  · subst k
    rw [Equiv.swap_apply_right,axis_self,axis_other h]
    ring
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,axis_other (Ne.symm hj),axis_other (Ne.symm hi)]
  ring

private theorem rigid_mirror (a : Cube) (y : Point 2)
    (h : ∀ x k, (action.motion a).rigid.motion x k = (mirror y).motion x k) :
    (action.motion a).rigid = mirror y := by
  have hm : a.matrix = householder y := by
    rw [Matrix.ext_iff_mulVec]
    intro x
    rw [matrix_mulVec,← mirror_motion,← action_apply]
    exact funext (h x)
  change a.rigid = mirror y
  unfold rigid mirror
  simp only [hm]

theorem axisReflection_rigid (i : Fin 3) :
    (action.motion (axisReflection i)).rigid = mirror (e₀ i) :=
  rigid_mirror _ _ fun x k => (axisReflection_apply i x k).trans (mirror_axis i x k).symm

theorem exchange_rigid (i j : Fin 3) :
    (action.motion (exchange i j)).rigid = mirror (e₀ j - e₀ i) :=
  rigid_mirror _ _ fun x k => (exchange_apply i j x k).trans (mirror_exchange i j x k).symm

theorem axisReflection_sample (i : Fin 3) (X : TemperedField) :
    (action.motion (axisReflection i)).rigid.sample X = (mirror (e₀ i)).sample X := by
  rw [axisReflection_rigid]

theorem exchange_sample (i j : Fin 3) (X : TemperedField) :
    (action.motion (exchange i j)).rigid.sample X = (mirror (e₀ j - e₀ i)).sample X := by
  rw [exchange_rigid]

end UniqueCFT.Report.Spatial.Cube
end
