module

public import StressTensor.IsingIII.TTT.Wick.Scalar.Jet
import StressTensor.IsingIII.TTT.BasisKernel.Algebra

/-! The improved scalar vertex transforms by the square of the
frame scale. Symmetrizing removes the antisymmetric gradient terms,
then the trace-free test removes the scalar Hessian correction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open StressTensor.TwoPoint StressTensor.IsingIII.TTT.BasisKernel

private def raw (f g : Data) : Tensor :=
  (3 / 4 : ℝ) • vecMulVec (grad f) (grad g) -
    (1 / 8 : ℝ) • (g base • hess f + f base • hess g)

private theorem bilinear_eq (A : Tensor) (f g : Data) :
    bilinear A f g = contract (st A) (raw f g) := by
  simp only [bilinear, vertex, project_eq_st, contract, raw, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, vecMulVec_apply, smul_eq_mul, grad, hess, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem raw_transform (D : Frame) (f g : Data) :
    transform D.Q (raw f g) =
      (3 / 4 : ℝ) • vecMulVec (direction D f) (direction D g) -
        (1 / 8 : ℝ) • (g base • transform D.Q (hess f) + f base • transform D.Q (hess g)) := by
  have hd : transform D.Q (vecMulVec (grad f) (grad g)) =
      vecMulVec (direction D f) (direction D g) := by
    rw [transform, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
    rfl
  rw [raw, transform_sub, transform_smul, hd, transform_smul, transform_add,
    transform_smul, transform_smul]

/-- The gradient shifts from the two first derivatives cancel those of
the improved Hessian, leaving only a pure trace after symmetrization. -/
private theorem raw_action (D : Frame) (f g : Data) :
    raw (act D f) (act D g) + (raw (act D f) (act D g)).transpose =
      D.scale ^ 2 • (transform D.Q (raw f g) + (transform D.Q (raw f g)).transpose) -
      ((g base * correction D f + f base * correction D g) / 4) • (1 : Tensor) := by
  rw [raw_transform]
  ext i j
  have h₁ : (1 : Tensor) j i = (1 : Tensor) i j := by simp [Matrix.one_apply, eq_comm]
  simp only [raw, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, transpose_apply,
    vecMulVec_apply, smul_eq_mul, grad, hess, Matrix.of_apply, base, first, second, act, h₁]
  ring

private theorem contract_symmetric {A : Tensor} (ha : A.IsSymm) (B : Tensor) :
    contract A B.transpose = contract A B := by
  rw [contract_eq_trace, contract_eq_trace, transpose_transpose, ← Matrix.trace_transpose (A * B),
    transpose_mul, ha.eq, trace_mul_comm]

private theorem discard {A B C : Tensor} {s r : ℝ} (hs : A.IsSymm) (ht : A.trace = 0)
    (he : B + B.transpose = s • (C + C.transpose) - r • (1 : Tensor)) :
    contract A B = s * contract A C := by
  have ha (X Y : Tensor) : contract A (X + Y) = contract A X + contract A Y := by
    simp only [contract, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have hd (X Y : Tensor) : contract A (X - Y) = contract A X - contract A Y := by
    simp only [contract, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hm (t : ℝ) (X : Tensor) : contract A (t • X) = t * contract A X := by
    simp only [contract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have h₁ : contract A 1 = 0 := by rw [contract_eq_trace, transpose_one, Matrix.mul_one, ht]
  have h := congrArg (contract A) he
  rw [ha, hd, hm, hm, ha, contract_symmetric hs, contract_symmetric hs, h₁] at h
  linarith only [h]

/-- Conformal covariance of the improved scalar stress on two arbitrary
half-edge jets. Neither jet needs a harmonicity condition. -/
theorem bilinear_act {D : Frame} (hQ : D.Q.transpose * D.Q = 1) (A : Tensor) (f g : Data) :
    bilinear (transform D.Q A) (act D f) (act D g) = D.scale ^ 2 * bilinear A f g := by
  have he := discard (A := st (transform D.Q A)) (Polar.symmetric _) (Polar.traceless _)
    (raw_action D f g)
  rw [st_transform hQ, contract_transform hQ] at he
  rw [bilinear_eq, bilinear_eq, st_transform hQ, he]

end StressTensor.IsingIII.TTT.Wick.Scalar
end
