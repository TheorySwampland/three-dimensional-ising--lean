module

public import StressTensor.TwoPoint.Geometry
import Mathlib.Analysis.Matrix.Spectrum

/-! A reflection in any eigenvector of a symmetric tensor fixes it.
The corresponding two-point pairing is positive for every nonzero tensor. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance.Template

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint (reflection_symm reflection_sq)

/-- Along an eigendirection the inversion commutes with the polarization. -/
theorem transform_eigendirection {A : Tensor} (hA : A.IsSymm) {y : Point 2}
    (hy : y ≠ 0) {c : ℝ} (he : A *ᵥ y = c • y) :
    transform (inversionMatrix y) A = A := by
  have hcomm : inversionMatrix y * A = A * inversionMatrix y := by
    rw [inversionMatrix, sub_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul, mul_vecMulVec, ← mulVec_transpose, hA.eq, he, vecMulVec_smul, smul_vecMulVec]
  rw [transform, reflection_symm, hcomm, Matrix.mul_assoc, reflection_sq hy, mul_one]

/-- Every nonzero symmetric polarization has a direction with positive pairing. -/
theorem positive_direction {A : Tensor} (hA : A.IsSymm) (hne : A ≠ 0) :
    ∃ y : Point 2, y ≠ 0 ∧ 0 < contract A (transform (inversionMatrix y) A) := by
  have hH : A.IsHermitian := (conjTranspose_eq_transpose_of_trivial A).trans hA.eq
  let y : Point 2 := (hH.eigenvectorBasis 0).ofLp
  have hy : y ≠ 0 := fun h =>
    hH.eigenvectorBasis.orthonormal.ne_zero 0 ((WithLp.ofLp_eq_zero 2).mp h)
  refine ⟨y, hy, ?_⟩
  rw [transform_eigendirection hA hy (hH.mulVec_eigenvectorBasis 0), contract]
  have hm : ∃ i j, A i j ≠ 0 := by
    by_contra! hz
    exact hne (Matrix.ext hz)
  obtain ⟨i, j, hij⟩ := hm
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨j, Finset.mem_univ _, mul_self_pos.mpr hij⟩⟩

end StressTensor.IsingIII.Covariance.Template
