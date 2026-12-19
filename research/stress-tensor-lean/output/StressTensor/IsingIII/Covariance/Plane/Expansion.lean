module

public import StressTensor.IsingIII.Covariance.Plane.Kernel
import StressTensor.Template

/-! Expanding the two reflected indices gives a scalar, a quadratic
form and a product of two quadratic forms. This expansion is exact. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Plane

open MeasureTheory Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {A D : Tensor}

/-- Inner product of the two vectors obtained by acting on the displacement. -/
def quadratic (A D : Tensor) (x : Point 2) := (A *ᵥ x) ⬝ᵥ (D *ᵥ x)

/-- Both contractions along the displacement. -/
def quartic (A D : Tensor) (x : Point 2) := (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ D *ᵥ x)

theorem contract_dyad (x y : Point 2) (A : Tensor) :
    contract (vecMulVec x y) A = x ⬝ᵥ A *ᵥ y := by
  simp only [contract, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem reflection_expansion (hD : D.IsSymm) (x : Point 2) :
    transform (inversionMatrix x) D =
      let c := 2 / radius x ^ 2
      D - c • vecMulVec x (D *ᵥ x) -
        c • (vecMulVec (D *ᵥ x) x - c • ((x ⬝ᵥ D *ᵥ x) • vecMulVec x x)) := by
  rw [transform, reflection_symm, inversionMatrix, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, vecMulVec_mul, ← mulVec_transpose, hD.eq, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, mul_vecMulVec D,
    vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_comm (D *ᵥ x) x]

theorem reflected_contract (hA : A.IsSymm) (hD : D.IsSymm) (x : Point 2) :
    contract A (transform (inversionMatrix x) D) =
      contract A D - 4 / radius x ^ 2 * quadratic A D x +
        4 / radius x ^ 4 * quartic A D x := by
  have he : x ⬝ᵥ A *ᵥ (D *ᵥ x) = (A *ᵥ x) ⬝ᵥ (D *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
  rw [contract_comm A, reflection_expansion hD]
  dsimp only
  rw [contract_sub_left, contract_sub_left, contract_smul_left, contract_smul_left,
    contract_sub_left, contract_smul_left, contract_smul_left, contract_dyad,
    contract_dyad, contract_dyad, contract_comm D A, he, dotProduct_comm (D *ᵥ x) (A *ᵥ x)]
  simp only [quadratic, quartic, div_eq_mul_inv, ← inv_pow]
  ring

/-- Separate the three radial weights before averaging the angular terms. -/
theorem kernel_expansion (hA : A.IsSymm) (hD : D.IsSymm) (t : ℝ) (p : ℝ × ℝ) :
    kernel A D (slice t p) =
      contract A D * Radial.weight t 3 p -
        4 * quadratic A D (slice t p) * Radial.weight t 4 p +
        4 * quartic A D (slice t p) * Radial.weight t 5 p := by
  rw [kernel, reflected_contract hA hD]
  simp only [Radial.weight, ← slice_radius, ← pow_mul, div_eq_mul_inv, ← inv_pow]
  ring

end StressTensor.IsingIII.Covariance.Plane
end
