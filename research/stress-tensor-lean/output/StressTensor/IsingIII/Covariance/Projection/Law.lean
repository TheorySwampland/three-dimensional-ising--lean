module

public import StressTensor.IsingIII.Covariance.Projection
import StressTensor.Template
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! The projection annihilates the longitudinal direction and removes
the two-dimensional trace. It preserves symmetry and is idempotent. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {k : Point 2}

theorem transverse_symmetric (k : Point 2) : (transverse k).IsSymm := by
  change (transverse k).transpose = _
  simp only [transverse, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem transverse_mulVec (k : Point 2) : transverse k *ᵥ k = 0 := by
  by_cases hk : k = 0
  · rw [hk, mulVec_zero]
  have hr := (UniqueCFT.radius_pos_of_ne k hk).ne'
  rw [transverse, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    ← UniqueCFT.radius_sq_eq_dotProduct]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, Pi.zero_apply]
  field_simp
  ring

theorem transverse_idempotent (k : Point 2) :
    transverse k * transverse k = transverse k := by
  conv_lhs => rhs; unfold transverse
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec,
    transverse_mulVec, zero_vecMulVec, smul_zero, sub_zero]

/-- The trace equals the dimension of the momentum-orthogonal plane. -/
theorem transverse_trace (hk : k ≠ 0) : (transverse k).trace = 2 := by
  have hr := pow_ne_zero 2 (UniqueCFT.radius_pos_of_ne k hk).ne'
  rw [transverse, trace_sub, trace_smul, trace_vecMulVec, ← UniqueCFT.radius_sq_eq_dotProduct,
    smul_eq_mul, inv_mul_cancel₀ hr, trace_one, Fintype.card_fin]
  norm_num

theorem tt_symmetric (k : Point 2) {D : Tensor} (hD : D.IsSymm) : (tt k D).IsSymm :=
  (transform_symm _ hD).sub ((transverse_symmetric k).smul _)

theorem tt_transverse (k : Point 2) (D : Tensor) : tt k D *ᵥ k = 0 := by
  rw [tt, transform, (transverse_symmetric k).eq, sub_mulVec, ← mulVec_mulVec, smul_mulVec,
    transverse_mulVec, mulVec_zero, smul_zero, sub_zero]

theorem transverse_contract (k : Point 2) (D : Tensor) :
    contract (transverse k) D = (D * transverse k).trace := by
  rw [contract_comm, contract_eq_trace, (transverse_symmetric k).eq]

/-- Both indices have been projected before removing the two-dimensional trace. -/
theorem tt_trace (hk : k ≠ 0) (D : Tensor) : (tt k D).trace = 0 := by
  rw [tt, trace_sub, trace_smul, transverse_trace hk, smul_eq_mul,
    transform, (transverse_symmetric k).eq, trace_mul_cycle, transverse_idempotent,
    trace_mul_comm, transverse_contract]
  ring

theorem tt_idempotent (hk : k ≠ 0) (D : Tensor) : tt k (tt k D) = tt k D := by
  have hl : transverse k * tt k D = tt k D := by
    rw [tt, transform, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      transverse_idempotent, Matrix.mul_smul, transverse_idempotent]
  have hr : tt k D * transverse k = tt k D := by
    rw [tt, transform, (transverse_symmetric k).eq, Matrix.sub_mul, Matrix.mul_assoc,
      transverse_idempotent, Matrix.smul_mul, transverse_idempotent]
  rw [tt, transform, (transverse_symmetric k).eq, hl, hr,
    transverse_contract, hr, tt_trace hk, zero_div, zero_smul, sub_zero]

/-- Every symmetric transverse traceless matrix is fixed by the projection. -/
theorem tt_fixed {D : Tensor} (hD : D.IsSymm) (ht : D.trace = 0) (hv : D *ᵥ k = 0) :
    tt k D = D := by
  have hr : D * transverse k = D := by
    rw [transverse, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, hv,
      zero_vecMulVec, smul_zero, sub_zero]
  have hl : transverse k * D = D := by
    simpa only [transpose_mul, (transverse_symmetric k).eq, hD.eq] using
      congrArg Matrix.transpose hr
  rw [tt, transform, (transverse_symmetric k).eq, hl, hr, transverse_contract, hr,
    ht, zero_div, zero_smul, sub_zero]

end StressTensor.IsingIII.Covariance
