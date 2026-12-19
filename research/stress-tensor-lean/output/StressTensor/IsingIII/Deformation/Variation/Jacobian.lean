module

public import StressTensor.IsingIII.Deformation.Variation.Derivative
import StressTensor.IsingIII.Deformation.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The absolute Jacobian is smooth and positive throughout the motion.
At zero time the derivative of the determinant is the trace of the
initial velocity gradient, with the sign of the inverse motion. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation.Motion

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff

variable {v : Fin 3 → RealTest} (B : Motion v)

private theorem determinant_ne (t : ℝ) (x : Point 2) : (fderiv ℝ (B.φ t) x).det ≠ 0 := by
  let F : Change := ⟨B.φ t, fun _ => 1, B.smooth_time t, B.inverse t,
    contDiff_const, fun _ => one_pos⟩
  exact (mul_ne_zero_iff.mp ((F.det_mul_inverse x).trans_ne one_ne_zero)).1

theorem jac_pos (t : ℝ) (x : Point 2) : 0 < B.jac t x :=
  abs_pos.mpr (B.determinant_ne t x)

private theorem determinant_zero (x : Point 2) : (fderiv ℝ (B.φ 0) x).det = 1 := by
  rw [B.deriv_zero]
  exact LinearMap.det_id

theorem jac_zero (x : Point 2) : B.jac 0 x = 1 := by
  rw [jac, B.determinant_zero, abs_one]

theorem jac_smooth : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => B.jac z.1 z.2) := by
  have entry (i j : Fin 3) : ContDiff ℝ ∞ (fun z : ℝ × Point 2 =>
      fderiv ℝ (B.φ z.1) z.2 (Pi.single j 1) i) :=
    (contDiff_apply ℝ _ i).comp (B.deriv_smooth.clm_apply contDiff_const)
  have hd : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => (fderiv ℝ (B.φ z.1) z.2).det) := by
    simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_apply',
      LinearMap.toMatrix'_apply]
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => entry (σ i) i)
  exact hd.abs fun z => B.determinant_ne z.1 z.2

/-- At the identity only the diagonal product contributes to first order. -/
private theorem det_at_one {M : ℝ → Tensor} {V : Fin 3 → Fin 3 → ℝ}
    (hM : M 0 = 1) (hd : ∀ i j, HasDerivAt (fun t => M t i j) (V i j) 0) :
    HasDerivAt (fun t => (M t).det) (V 0 0 + V 1 1 + V 2 2) 0 := by
  have term (i j k : Fin 3) := ((hd 0 i).fun_mul (hd 1 j)).fun_mul (hd 2 k)
  have h₁ := ((term 0 1 2).fun_sub (term 0 2 1)).fun_sub (term 1 0 2)
  have h₂ := ((h₁.fun_add (term 1 2 0)).fun_add (term 2 0 1)).fun_sub (term 2 1 0)
  simp_rw [Matrix.det_fin_three]
  refine h₂.congr_deriv ?_
  norm_num [hM, Matrix.one_apply]

private theorem det_tangent (x : Point 2) :
    HasDerivAt (fun t => (fderiv ℝ (B.φ t) x).det) (-(divergence v x)) 0 := by
  let M (t : ℝ) := LinearMap.toMatrix' (fderiv ℝ (B.φ t) x).toLinearMap
  have hM : M 0 = 1 := by
    unfold M
    rw [B.deriv_zero]
    exact LinearMap.toMatrix'_id
  have hd (i j : Fin 3) : HasDerivAt (fun t => M t i j) (-(partialTest j (v i) x)) 0 := by
    have h := hasDerivAt_pi.mp (B.tangent_deriv x (Pi.single j 1)) i
    have hv := fderiv_pi (φ := fun k => (v k : Point 2 → ℝ)) (fun k => (v k).differentiable x)
    unfold Strain.velocity at h
    rw [hv] at h
    rw [Ward.partial_apply]
    exact h
  have ht := det_at_one (V := fun i j => -(partialTest j (v i) x)) hM hd
  simp only [M, LinearMap.det_toMatrix'] at ht
  refine ht.congr_deriv ?_
  rw [divergence, sum_apply, Fin.sum_univ_three]
  ring

/-- The initial Jacobian variation is minus the divergence since the
motion acts by the inverse change of coordinates on the test. -/
theorem jac_tangent (x : Point 2) :
    HasDerivAt (fun t => B.jac t x) (-(divergence v x)) 0 := by
  have hd := B.det_tangent x
  have hp : 0 < (fderiv ℝ (B.φ 0) x).det := (B.determinant_zero x).symm ▸ one_pos
  exact hd.congr_of_eventuallyEq
    ((hd.continuousAt.eventually_const_lt hp).mono fun _ hr => abs_of_pos hr)

end StressTensor.IsingIII.Deformation.Variation.Motion
