module

public import StressTensor.Primary.Frame
import Mathlib.Tactic.Ring

/-!
A mirror-equivariant reading that agrees on the two tilted axes is
constant on the unit sphere.  The first step moves an ordered orthogonal
frame by two reflections.  The second step uses a common perpendicular.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Detect

open UniqueCFT.Radial QFTInfra.Foundation
open UniqueCFT (radius_pos_of_ne)
open StressTensor.Primary.Frame
open QFTModel.Ising3D.QuantumFieldTheory

theorem common_axis {x : Point 2} :
    ∃ z : Point 2, radius z = 1 ∧ x ⬝ᵥ z = 0 ∧ axis 0 ⬝ᵥ z = 0 := by
  let v := x 1 • axis 2 - x 2 • axis 1
  by_cases hv : v = 0
  · have hx := congrFun hv 2
    simp only [v,Pi.sub_apply,Pi.smul_apply,axis_self,smul_eq_mul,mul_one,
      axis_other (by decide : (1 : Fin 3) ≠ 2),mul_zero,sub_zero,Pi.zero_apply] at hx
    refine ⟨axis 1,radius_axis _,by rw [dot_axis,hx],?_⟩
    rw [axis_dot,axis_other (by decide)]
  have hxv : x ⬝ᵥ v = 0 := by
    unfold v
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis]
    simp only [smul_eq_mul]
    ring
  have hav : axis 0 ⬝ᵥ v = 0 := by
    rw [axis_dot]
    simp [v,axis]
  have hr := radius_pos_of_ne v hv
  refine ⟨(radius v)⁻¹ • v,?_,?_,?_⟩
  · rw [radius_scale (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  · rw [dotProduct_smul,hxv,smul_zero]
  · rw [dotProduct_smul,hav,smul_zero]

theorem frame_constant {V : Type*} (F : Point 2 → V)
    (h : ∀ (v x y : Point 2), radius x = 1 → radius y = 1 →
      F x = F y → F ((mirror v).motion x) = F ((mirror v).motion y))
    (he : F plus = F minus) {x : Point 2} (hx : radius x = 1) :
    F x = F (axis 0) := by
  have step (y z : Point 2) (hy : radius y = 1) (hz : radius z = 1) (hd : y ⬝ᵥ z = 0) :
      F y = F z := by
    obtain ⟨u,v,h₁,h₂⟩ := from_diagonal hy hz hd
    rw [← h₁,← h₂]
    exact h v _ _ (by rw [mirror_radius,plus_radius]) (by rw [mirror_radius,minus_radius])
      (h u _ _ plus_radius minus_radius he)
  obtain ⟨z,hz,h₁,h₂⟩ := common_axis (x := x)
  exact (step x z hx hz h₁).trans (step _ _ (radius_axis _) hz h₂).symm

end StressTensor.Shear.Detect
