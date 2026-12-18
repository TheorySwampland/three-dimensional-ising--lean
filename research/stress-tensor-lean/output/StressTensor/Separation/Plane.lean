module

public import StressTensor.Separation.Collision
public import StressTensor.Separation.Diagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A reflected coordinate plane suffices to pass through every desired
direction. No continuous choice of frames on the sphere is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

def planar : ℂ →L[ℝ] Point 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => ![z.re,z.im,0]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro a x; ext i; fin_cases i <;> simp }

theorem planar_apply (z : ℂ) : planar z = ![z.re,z.im,0] := rfl

theorem planar_one : planar 1 = axis 0 := by
  rw [planar_apply]
  ext i
  fin_cases i <;> simp [axis]

theorem planar_radius (z : ℂ) : radius (planar z) = ‖z‖ := by
  suffices radius (planar z) ^ 2 = ‖z‖ ^ 2 from
    (sq_eq_sq₀ (by rw [radius_is_norm]; exact norm_nonneg _) (norm_nonneg _)).mp this
  rw [radius_sq, planar_apply, Complex.sq_norm]
  simp [sqLength,dotProduct, Fin.sum_univ_succ, Complex.normSq_apply]

theorem planar_turn (θ : ℝ) : planar (wave 1 θ) = planeTurn 0 1 (θ/2) (axis 0) := by
  rw [wave_one, map_add, map_smul, map_smul, plane_decomposition]
  simp only [planar_apply]
  ext i
  fin_cases i <;> simp [axis]

def mirrorMap (w : Point 2) : Point 2 →L[ℝ] Point 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := (mirror w).motion
      map_add' := by intro x y; rw [mirror_motion, mirror_motion, mirror_motion, Matrix.mulVec_add]
      map_smul' := by intro c x; exact mirror_smul _ _ _ }

theorem mirrorMap_apply (w x : Point 2) : mirrorMap w x = (mirror w).motion x := rfl

def plane (w : Point 2) := (mirrorMap w).comp planar

theorem plane_radius (w : Point 2) (z : ℂ) : radius (plane w z) = ‖z‖ := by
  rw [plane, ContinuousLinearMap.comp_apply, mirrorMap_apply, mirror_radius, planar_radius]

theorem plane_ne_zero (w : Point 2) {z : ℂ} (hz : z ≠ 0) : plane w z ≠ 0 := by
  intro h
  have hh := plane_radius w z
  rw [h,radius_is_norm,WithLp.toLp_zero,norm_zero] at hh
  exact hz (norm_eq_zero.mp hh.symm)

theorem plane_real (w : Point 2) (r : ℝ) : plane w r = r • plane w 1 := by
  rw [← map_smul]
  simp [Complex.real_smul]

theorem plane_direction (v : Point 2) (hv : radius v = 1) :
    plane (axis 0-v) 1 = v := by
  rw [plane, ContinuousLinearMap.comp_apply, planar_one, mirrorMap_apply]
  exact mirror_compare (by rw [← radius_sq, ← radius_sq, hv, radius_axis])

theorem exists_plane (v : Point 2) (hv : v ≠ 0) :
    ∃ w : Point 2, ∃ r : ℝ, 0 < r ∧ r • plane w 1 = v := by
  have hp : 0 < radius v := by
    rw [radius_is_norm, norm_pos_iff]
    simpa using hv
  have hu : radius ((radius v)⁻¹ • v) = 1 := by
    rw [radius_scale (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  exact ⟨_,radius v,hp,by rw [plane_direction _ hu, smul_inv_smul₀ hp.ne']⟩

theorem wave_ne_zero (θ : ℝ) : wave 1 θ ≠ 0 := Complex.exp_ne_zero _

end StressTensor.Separation
end
