module

public import StressTensor.IsingIII.WardCharge.Conformal.Orbit
import StressTensor.IsingIII.WardCharge.Conformal.Geometry
import StressTensor.IsingIII.WardCharge.Conformal.Similarity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The two factors in conformal covariance. The frame action
differentiates to a commutator, and each scale contributes its own
dimension times the local dilation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {M : Motion} {g : Generator} {u : Point 2} {k m : ℕ}
    {x : Config 2 k} {y : Config 2 m}

/-- The right index picks up the transpose of the skew generator. -/
theorem Motion.At.transform_deriv (h : M.At g u) (A : Tensor) :
    HasDerivAt (fun t => transform (M.frame t u) A)
      (rotation g u * A - A * rotation g u) 0 := by
  have hc : HasDerivAt (fun _ : ℝ => A) 0 0 :=
    open scoped Matrix.Norms.Operator in hasDerivAt_const 0 A
  have hd := matrix_deriv (matrix_deriv h.frame_deriv hc) (matrix_transpose_deriv h.frame_deriv)
  simpa only [transform, h.frame_zero, Matrix.transpose_one, rotation_skew,
    mul_zero, add_zero, mul_one, one_mul, mul_neg, sub_eq_add_neg] using hd

theorem Motion.At.transform_deriv_entry (h : M.At g u) (A : Tensor) (i j : Fin 3) :
    HasDerivAt (fun t => transform (M.frame t u) A i j)
      ((rotation g u * A - A * rotation g u) i j) 0 :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp (h.transform_deriv A) i) j

private theorem stress_scale_deriv (hx : ∀ i, M.At g (x i)) :
    HasDerivAt (fun t => ∏ i, M.scale t (x i) ^ 3)
      (3 * ∑ i, dilation g (x i)) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i _ => (hx i).scale_deriv.fun_pow 3)
  simp only [fun i => (hx i).scale_zero, one_pow, Finset.prod_const_one, one_smul,
    mul_one, ← Finset.mul_sum] at h
  norm_num at h
  exact h

private theorem magnetic_scale_deriv (hy : ∀ i, M.At g (y i)) (Δ : ℝ) :
    HasDerivAt (fun t => ∏ i, M.scale t (y i) ^ Δ)
      (Δ * ∑ i, dilation g (y i)) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i _ => (hy i).scale_deriv.rpow_const (p := Δ)
      (.inl (by rw [(hy i).scale_zero]; exact one_ne_zero)))
  simpa only [fun i => (hy i).scale_zero, Real.one_rpow, Finset.prod_const_one, one_smul,
    mul_one, ← Finset.mul_sum, mul_comm _ Δ] using h

/-- The Jacobian factor in the mixed primary transformation. -/
theorem orbit_scale_deriv (hx : ∀ i, M.At g (x i)) (hy : ∀ j, M.At g (y j)) (Δ : ℝ) :
    HasDerivAt (fun t => (∏ i, M.scale t (x i) ^ 3) * (∏ j, M.scale t (y j) ^ Δ))
      (3 * ∑ i, dilation g (x i) + Δ * ∑ j, dilation g (y j)) 0 := by
  simpa only [fun i => (hx i).scale_zero, fun j => (hy j).scale_zero, one_pow, Real.one_rpow,
    Finset.prod_const_one, one_mul, mul_one] using
    (stress_scale_deriv hx).fun_mul (magnetic_scale_deriv hy Δ)

end StressTensor.IsingIII.WardCharge.Conformal
end
