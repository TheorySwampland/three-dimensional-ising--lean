module

public import StressTensor.IsingIII.WardCharge.Conformal.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Rotation curves and first derivatives for the similarity part of a
conformal motion. The operator norm is used only inside derivative proofs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge

open Matrix
open NormedSpace (exp)

/-- The rotation through the identity with infinitesimal matrix R. -/
def spin (R : Tensor) (t : ℝ) : Tensor := exp (t • R)

theorem spin_zero (R : Tensor) : spin R 0 = 1 := by
  rw [spin, zero_smul, NormedSpace.exp_zero]

theorem spin_orthogonal {R : Tensor} (hR : R.transpose = -R) (t : ℝ) :
    (spin R t).transpose * spin R t = 1 := by
  rw [spin, ← Matrix.exp_transpose, transpose_smul, hR, smul_neg,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • R)).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

theorem spin_deriv (R : Tensor) : HasDerivAt (spin R) R 0 :=
  open scoped Matrix.Norms.Operator in
  (hasDerivAt_exp_smul_const R (0 : ℝ)).congr_deriv (by simp)

private def act : Tensor →L[ℝ] Point 2 →L[ℝ] Point 2 :=
  LinearMap.toContinuousLinearMap {
    toFun A := A.toLin'.toContinuousLinearMap
    map_add' A B := by ext x i; exact congrFun (Matrix.add_mulVec A B x) i
    map_smul' c A := by ext x i; exact congrFun (Matrix.smul_mulVec c A x) i
  }

theorem mulVec_deriv {Q : ℝ → Tensor} {R : Tensor} {z : ℝ → Point 2} {v : Point 2}
    (hQ : HasDerivAt Q R 0) (hz : HasDerivAt z v 0) :
    HasDerivAt (fun t => (Q t).mulVec (z t)) (R.mulVec (z 0) + (Q 0).mulVec v) 0 :=
  open scoped Matrix.Norms.Operator in
  (act.hasFDerivAt.comp_hasDerivAt 0 hQ).clm_apply hz

theorem matrix_deriv {P Q : ℝ → Tensor} {R S : Tensor}
    (hP : HasDerivAt P R 0) (hQ : HasDerivAt Q S 0) :
    HasDerivAt (fun t => P t * Q t) (R * Q 0 + P 0 * S) 0 :=
  open scoped Matrix.Norms.Operator in hP.fun_mul hQ

theorem matrix_transpose_deriv {Q : ℝ → Tensor} {R : Tensor} (hQ : HasDerivAt Q R 0) :
    HasDerivAt (fun t => (Q t).transpose) R.transpose 0 :=
  open scoped Matrix.Norms.Operator in
  (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt 0 hQ

end StressTensor.IsingIII.WardCharge.Conformal
end
