module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! Schwartz pullback maps for orthogonal changes of coordinates. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- The continuous linear equivalence of three-space induced by an orthogonal matrix. -/
def rotationPointEquiv (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) :
    Point 2 ≃L[ℝ] Point 2 :=
  (LinearEquiv.ofLinearMap (f := Q.mulVecLin) (g := Q.transpose.mulVecLin)
    (by rw [← Matrix.mulVecLin_mul, mul_eq_one_comm.mp hQ, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, hQ, Matrix.mulVecLin_one])).toContinuousLinearEquiv

/-- Precomposition of a joint test by applying the same orthogonal matrix to every argument. -/
def rotationTestCLM {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) :
    Test 2 n →L[ℂ] Test 2 n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrRight fun _ : Fin n => rotationPointEquiv Q hQ)

@[simp]
theorem rotationTestCLM_apply {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (f : Test 2 n) (x : Config 2 n) :
    rotationTestCLM Q hQ f x = f (fun i => Q.mulVec (x i)) :=
  rfl

/-- Precomposition of a real one-point test by an orthogonal matrix. -/
def rotationRealTestCLM (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) :
    RealTest →L[ℝ] RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (rotationPointEquiv Q hQ)

@[simp]
theorem rotationRealTestCLM_apply (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (f : RealTest) (x : Point 2) :
    rotationRealTestCLM Q hQ f x = f (Q.mulVec x) :=
  rfl

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
