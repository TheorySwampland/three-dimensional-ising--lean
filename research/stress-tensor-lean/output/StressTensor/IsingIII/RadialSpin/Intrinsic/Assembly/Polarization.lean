module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Assembly.Basic

/-! Extend a rotation law for the nine observed entries to every real
matrix. The two slots of a single matrix unit transform by the two
corresponding columns of the rotation. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open UniqueCFT.Radial
open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {μ : FieldLaw}

/-- Testing equality of two linear readings only requires the matrix units. -/
theorem polarization_of_single (x y : Space μ) (W W' : Tensor →ₗ[ℝ] Space μ)
    (h : ∀ k l, ⟪x, W (Matrix.single k l 1)⟫ = ⟪y, W' (Matrix.single k l 1)⟫)
    (A : Tensor) : ⟪x, W A⟫ = ⟪y, W' A⟫ := by
  rw [← assemble_entries W, ← assemble_entries W']
  simp only [assemble_apply, inner_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact (real_inner_smul_right x (W (Matrix.single k l 1)) (A k l)).trans
    ((congrArg (A k l * ·) (h k l)).trans
      (real_inner_smul_right y (W' (Matrix.single k l 1)) (A k l)).symm)

theorem assemble_rotate_pair (U : Fin 3 → Fin 3 → Space μ) (x y : Space μ) (O : Tensor)
    (h : ∀ k l, ⟪x, U k l⟫ = ∑ r, ∑ s, (O r k * O s l) * ⟪y, U r s⟫)
    (A : Tensor) : ⟪x, assemble U A⟫ = ⟪y, assemble U (transform O A)⟫ := by
  let W : Tensor →ₗ[ℝ] Space μ := {
    toFun B := assemble U (transform O B)
    map_add' B C := by simp only [transform, Matrix.mul_add, Matrix.add_mul, map_add]
    map_smul' c B := by
      simp only [transform, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, map_smul]
  }
  refine polarization_of_single x y (assemble U) W ?_ A
  intro k l
  change ⟪x, assemble U (Matrix.single k l 1)⟫ =
    ⟪y, assemble U (transform O (Matrix.single k l 1))⟫
  rw [assemble_single, h, assemble_apply, transform, Matrix.single_eq_single_vecMulVec_single,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  simp only [inner_sum, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  exact (real_inner_smul_right y (U r s) (O r k * O s l)).symm

end StressTensor.IsingIII.RadialSpin.Intrinsic
