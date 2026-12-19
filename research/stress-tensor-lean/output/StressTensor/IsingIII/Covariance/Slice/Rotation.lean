module

public import StressTensor.IsingIII.Covariance.Integral
import StressTensor.Lower.Frame

/-! Rotate the transverse profile to the plane of unit third coordinate.
The cyclic permutation leaves the two planar parameters in their original order. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Slice

open Matrix MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

private theorem cycle_apply (u v w : ℝ) :
    Lower.frame 2 *ᵥ ![u, v, w] = ![w, u, v] := by
  funext i
  fin_cases i <;> simp [Lower.frame, mulVec, dotProduct, Fin.sum_univ_three]

private theorem cycle_axis : Lower.frame 2 *ᵥ Pi.single 2 1 = axis := by
  have he : (Pi.single 2 1 : Point 2) = ![0, 0, 1] := by
    funext i
    fin_cases i <;> simp
  rw [he, cycle_apply, axis]

private theorem cycle_value (C : ℝ) (A D : Tensor) (p : ℝ × ℝ) :
    C / radius ![p.1, p.2, 1] ^ 6 * contract A (transform (inversionMatrix ![p.1, p.2, 1]) D) =
      C / radius (Plane.slice 1 p) ^ 6 * contract (transform (Lower.frame 2) A)
        (transform (inversionMatrix (Plane.slice 1 p)) (transform (Lower.frame 2) D)) := by
  have he := kernel_rotate (Lower.frame_orthogonal 2) A D ![p.1, p.2, 1]
  rw [cycle_apply] at he
  simp only [div_eq_mul_inv, mul_assoc]
  exact congrArg (C * ·) he.symm

/-- Absolute integrability on the unit third-coordinate plane holds
even for arbitrary test matrices. -/
theorem integrable_third (C : ℝ) (A D : Tensor) :
    Integrable (fun p : ℝ × ℝ => C / radius ![p.1, p.2, 1] ^ 6 *
      contract A (transform (inversionMatrix ![p.1, p.2, 1]) D)) volume := by
  simp_rw [cycle_value C A D, div_eq_mul_inv, mul_assoc]
  exact (Plane.integrable_slice _ _ one_ne_zero).const_mul C

/-- The coefficient is unchanged after rotating the normal to the
third coordinate and transporting both polarizations together. -/
theorem integral_third (C : ℝ) {A D : Tensor} (hA : A.IsSymm) (htA : A.trace = 0)
    (hD : D.IsSymm) (htD : D.trace = 0) :
    (∫ p : ℝ × ℝ, C / radius ![p.1, p.2, 1] ^ 6 *
      contract A (transform (inversionMatrix ![p.1, p.2, 1]) D)) =
      Real.pi * C / 4 * contract A (tt (Pi.single 2 1) D) := by
  have hQ := Lower.frame_orthogonal 2
  simp_rw [cycle_value C A D]
  rw [Plane.integral_plane C one_ne_zero
    (transform_symm _ hA) ((transform_trace hQ A).trans htA)
    (transform_symm _ hD) ((transform_trace hQ D).trans htD),
    one_pow, mul_one, ← cycle_axis, tt_rotate hQ, contract_transform hQ]

end StressTensor.IsingIII.Covariance.Slice
end
