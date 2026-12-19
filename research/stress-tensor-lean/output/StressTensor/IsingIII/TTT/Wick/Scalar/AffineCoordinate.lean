module

public import StressTensor.IsingIII.TTT.Wick.Scalar.Jet
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Gradient and Hessian contractions of scalar two-jets. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Matrix Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open scoped Topology ContDiff

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

private theorem scalar_apply (L : Point 2 →L[ℝ] ℝ) (v : Point 2) :
    L v = ∑ i : Index, v i * L (Pi.single i 1) := by
  conv => lhs; rw [← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

/-- Applying the derivative to a vector contracts it with the first jet. -/
theorem fderiv_eq_grad (f : Point 2 → ℝ) (x v : Point 2) :
    fderiv ℝ f x v = v ⬝ᵥ grad (atPoint f x) :=
  scalar_apply (fderiv ℝ f x) v

/-- The coordinate Hessian records the outer derivative first. -/
theorem second_entry {f : Point 2 → ℝ} {x : Point 2} (hf : ContDiffAt ℝ ∞ f x)
    (i j : Index) :
    fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) = hess (atPoint f x) i j := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change _ = fderiv ℝ (fun u => fderiv ℝ f u (Pi.single j 1)) x (Pi.single i 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

theorem fderiv_eq_hess {f : Point 2 → ℝ} {x : Point 2} (hf : ContDiffAt ℝ ∞ f x)
    (v w : Point 2) :
    fderiv ℝ (fderiv ℝ f) x v w = v ⬝ᵥ (hess (atPoint f x)).mulVec w := by
  have he := scalar_apply ((fderiv ℝ (fderiv ℝ f) x).flip w) v
  simp only [ContinuousLinearMap.flip_apply] at he
  rw [he, dotProduct]
  refine Finset.sum_congr rfl fun i _ => congrArg (v i * ·) ?_
  rw [scalar_apply, mulVec_apply, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [second_entry hf, row_apply, mul_comm]

theorem fderiv_transform (f : Point 2 → ℝ) (x : Point 2) (Q : Tensor) (i : Index) :
    fderiv ℝ f x (Q.transpose.mulVec (Pi.single i 1)) = Q.mulVec (grad (atPoint f x)) i := by
  rw [fderiv_eq_grad, mulVec_single_one]
  rfl

theorem fderiv_transform₂ {f : Point 2 → ℝ} {x : Point 2} (hf : ContDiffAt ℝ ∞ f x)
    (Q : Tensor) (i j : Index) :
    fderiv ℝ (fderiv ℝ f) x (Q.transpose.mulVec (Pi.single i 1))
      (Q.transpose.mulVec (Pi.single j 1)) = transform Q (hess (atPoint f x)) i j := by
  rw [fderiv_eq_hess hf, mulVec_single_one]
  change Q.mulVec ((hess (atPoint f x)).mulVec (Q.transpose.mulVec (Pi.single j 1))) i = _
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one, transform, Matrix.mul_assoc]
  rfl

end StressTensor.IsingIII.TTT.Wick.Scalar
end
