module

public import StressTensor.IsingIII.Covariance.Projection.Law
import StressTensor.Template
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! Symmetry and positivity of the polarization pairing in the
long-wavelength two-point response. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {k : Point 2}

/-- The TT projection is self-adjoint for full tensor contraction. -/
theorem tt_self_adjoint (k : Point 2) (A D : Tensor) :
    contract (tt k A) D = contract A (tt k D) := by
  have he : contract (transform (transverse k) A) D =
      contract A (transform (transverse k) D) := by
    simp only [contract_eq_trace, transform, transpose_mul,
      (transverse_symmetric k).eq, Matrix.mul_assoc]
    rw [trace_mul_comm (transverse k)]
    simp only [Matrix.mul_assoc]
  rw [tt, tt, contract_sub_left, contract_smul_left, contract_comm A,
    contract_sub_left, contract_smul_left, contract_comm (transform _ D), he]
  ring

/-- The response pairs exactly the projected parts of both inputs. -/
theorem contract_tt (hk : k ≠ 0) (A D : Tensor) :
    contract A (tt k D) = contract (tt k A) (tt k D) := by
  rw [tt_self_adjoint, tt_idempotent hk]

theorem contract_tt_self (hk : k ≠ 0) (A : Tensor) :
    contract A (tt k A) = ∑ i, ∑ j, tt k A i j ^ 2 := by
  rw [contract_tt hk]
  simp only [contract, sq]

theorem contract_tt_nonneg (hk : k ≠ 0) (A : Tensor) :
    0 ≤ contract A (tt k A) := by
  rw [contract_tt_self hk]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Zero response is equivalent to vanishing transverse traceless part. -/
theorem contract_tt_eq_zero_iff (hk : k ≠ 0) (A : Tensor) :
    contract A (tt k A) = 0 ↔ tt k A = 0 := by
  rw [contract_tt_self hk]
  constructor
  · intro h
    have hn (i : Fin 3) : 0 ≤ ∑ j, tt k A i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h
    ext i j
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (tt k A i j))).mp (he i (Finset.mem_univ _))
    exact sq_eq_zero_iff.mp (hrow j (Finset.mem_univ _))
  · intro h
    simp [h]

end StressTensor.IsingIII.Covariance
