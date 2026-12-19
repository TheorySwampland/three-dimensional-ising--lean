module

public import StressTensor.IsingIII.Deformation.Basic

/-! The chain rule on the inverse change identifies the two Jacobians.
Taking absolute values also covers orientation-reversing changes. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Change

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

variable (F : Change)

theorem inverse_deriv (x : Point 2) :
    (fderiv ℝ F.φ.symm (F.φ x)).comp (fderiv ℝ F.φ x) = ContinuousLinearMap.id ℝ (Point 2) := by
  have h := (F.inverse.differentiable (by simp) (F.φ x)).hasFDerivAt.comp x
    (F.smooth.differentiable (by simp) x).hasFDerivAt
  have he : F.φ.symm ∘ F.φ = id := funext F.φ.symm_apply_apply
  rw [he] at h
  exact h.unique (hasFDerivAt_id x)

theorem deriv_ne (x : Point 2) {e : Point 2} (he : radius e = 1) :
    fderiv ℝ F.φ x e ≠ 0 := by
  intro hz
  have h := DFunLike.congr_fun (F.inverse_deriv x) e
  rw [ContinuousLinearMap.comp_apply, hz, map_zero, ContinuousLinearMap.id_apply] at h
  rw [← h] at he
  norm_num [radius] at he

theorem det_mul_inverse (x : Point 2) :
    (fderiv ℝ F.φ x).det * (fderiv ℝ F.φ.symm (F.φ x)).det = 1 := by
  rw [mul_comm]
  calc
    _ = ((fderiv ℝ F.φ.symm (F.φ x)).comp (fderiv ℝ F.φ x)).det :=
      (LinearMap.det_comp (fderiv ℝ F.φ.symm (F.φ x)).toLinearMap
        (fderiv ℝ F.φ x).toLinearMap).symm
    _ = 1 := by
      rw [F.inverse_deriv]
      exact LinearMap.det_id

theorem inverse_det_ne (y : Point 2) : (fderiv ℝ F.φ.symm y).det ≠ 0 := by
  have h := F.det_mul_inverse (F.φ.symm y)
  rw [F.φ.apply_symm_apply] at h
  exact (mul_ne_zero_iff.mp (h.trans_ne one_ne_zero)).2

theorem weight_pos (y : Point 2) : 0 < F.weight y :=
  mul_pos (F.positive _) (abs_pos.mpr (F.inverse_det_ne y))

theorem jac_cancel (x : Point 2) :
    |(fderiv ℝ F.φ x).det| * F.weight (F.φ x) = F.a x := by
  rw [weight, F.φ.symm_apply_apply, mul_left_comm, ← abs_mul, F.det_mul_inverse, abs_one, mul_one]

end StressTensor.IsingIII.Deformation.Change
