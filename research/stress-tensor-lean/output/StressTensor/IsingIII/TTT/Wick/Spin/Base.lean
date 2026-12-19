module

public import StressTensor.IsingIII.TTT.Wick.Spin.Regular
import StressTensor.IsingIII.TTT.Wick.Majorana

/-! The undifferentiated Pauli propagator transforms by the local spin
frames at its ends. The Kelvin numerator fixes the global minus sign. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open StressTensor.TwoPoint

variable {x y : Point 2}

theorem line_base (hxy : x ≠ y) :
    line x y none none = ((1 / (4 * Real.pi * radius (x - y) ^ 3) : ℝ) : ℂ) • gamma (x - y) := by
  change spinEdge x y [] [] = _
  rw [spinEdge_eq]
  exact spinor_propagator hxy

theorem tau_ne (n : Point 2) : τ n ≠ 0 := by
  by_cases hn : n = 0
  · simp [τ, hn]
  rw [τ, ite_eq_right hn]
  exact neg_ne_zero.mpr (pow_ne_zero 2 (radius_pos_of_ne _ hn).ne')

theorem base_affine (n : Point 2) {r : ℝ} (hr : 0 < r) (v : Point 2) {x y : Point 2}
    (hxy : x ≠ y) : BaseLaw (fun z => r • (inversionMatrix n).mulVec z + v)
      (fun _ => affine n r) (τ n * r ^ 2)⁻¹ x y := by
  have hQ := affine_orthogonal n
  have hi : r • (inversionMatrix n).mulVec x + v ≠ r • (inversionMatrix n).mulVec y + v :=
    (Primary.move_injective hQ v hr).ne hxy
  rw [BaseLaw, line_base hi, line_base hxy, StressTensor.ThreePoint.similarity_radius hr hQ,
    add_sub_add_right_eq_sub, ← smul_sub, ← mulVec_sub, gamma_smul,
    Matrix.mul_smul, Matrix.smul_mul, affine_gamma]
  simp only [smul_smul, ← Complex.ofReal_mul]
  have ht := tau_ne n
  have hp := radius_pos_of_ne _ (sub_ne_zero.mpr hxy)
  congr 2
  field_simp

/-- The Clifford numerator has the opposite sign from the inverted
difference and contributes a squared radius at each end. -/
theorem kelvin_numerator (hx : x ≠ 0) (hy : y ≠ 0) :
    gamma x * gamma (x - y) * gamma y =
      ((-(radius x ^ 2 * radius y ^ 2) : ℝ) : ℂ) • gamma (Kelvin.inv x - Kelvin.inv y) := by
  have ex : -(radius x ^ 2 * radius y ^ 2) * (radius x ^ 2)⁻¹ = -(radius y ^ 2) := by
    have h := radius_pos_of_ne _ hx
    field_simp
  have ey : -(radius x ^ 2 * radius y ^ 2) * (radius y ^ 2)⁻¹ = -(radius x ^ 2) := by
    have h := radius_pos_of_ne _ hy
    field_simp
  rw [gamma_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (gamma x) (gamma y),
    gamma_sq, gamma_sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Kelvin.inv, Kelvin.inv, gamma_sub, gamma_smul, gamma_smul, smul_sub, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ex, ey, Complex.ofReal_neg, Complex.ofReal_neg,
    neg_smul, neg_smul, neg_sub_neg]

theorem base_kelvin (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    BaseLaw Kelvin.inv kelvin (-1) x y := by
  have hd : radius (Kelvin.inv x - Kelvin.inv y) =
      radius (x - y) / (radius x * radius y) := radius_sub_inversion hx hy
  rw [BaseLaw, line_base (Kelvin.inv_bijective.1.ne hxy), line_base hxy, hd]
  simp only [kelvin, Matrix.smul_mul, Matrix.mul_smul, kelvin_numerator hx hy, smul_smul,
    ← Complex.ofReal_mul]
  have hu := radius_pos_of_ne _ hx
  have hv := radius_pos_of_ne _ hy
  have hw := radius_pos_of_ne _ (sub_ne_zero.mpr hxy)
  congr 2
  field_simp

end StressTensor.IsingIII.TTT.Wick.Spin
end
