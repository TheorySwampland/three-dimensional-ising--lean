module

public import StressTensor.IsingIII.TTT.Wick.Spin.Frame

/-! A Pauli sandwich by a normal implements a reflection, including its
scalar factor. The derivative of the Kelvin spin frame is a Pauli term
plus a multiple of the frame itself. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open StressTensor.TwoPoint

theorem gamma_sub (x y : Point 2) : gamma (x - y) = gamma x - gamma y := by
  rw [sub_eq_add_neg, gamma_add, ← neg_one_smul ℝ y, gamma_smul, Complex.ofReal_neg,
    Complex.ofReal_one, neg_one_smul, sub_eq_add_neg]

theorem gamma_sq (x : Point 2) :
    gamma x * gamma x = ((radius x ^ 2 : ℝ) : ℂ) • (1 : SpinMatrix) := by
  apply smul_right_injective SpinMatrix (by norm_num : (2 : ℂ) ≠ 0)
  dsimp only
  rw [two_smul ℂ, gamma_anticommute, smul_smul, pairing, radius_sq_eq_dotProduct]

theorem gamma_reflect {n : Point 2} (hn : n ≠ 0) (v : Point 2) :
    gamma n * gamma v * gamma n =
      ((-(radius n ^ 2) : ℝ) : ℂ) • gamma ((inversionMatrix n).mulVec v) := by
  have he := congrArg (fun M : SpinMatrix => M * gamma n) (gamma_anticommute n v)
  rw [Matrix.add_mul, Matrix.mul_assoc (gamma v), gamma_sq, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul] at he
  have h₂ : (-(radius n ^ 2)) * (2 / radius n ^ 2 * (n ⬝ᵥ v)) = -(2 * (n ⬝ᵥ v)) := by
    have hr := radius_pos_of_ne _ hn
    field_simp
  rw [eq_sub_iff_add_eq.mpr he, reflection_apply, gamma_sub, gamma_smul, smul_sub, smul_smul,
    ← Complex.ofReal_mul, h₂]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_smul, pairing]
  abel

theorem affine_orthogonal (n : Point 2) :
    (inversionMatrix n).transpose * inversionMatrix n = 1 := by
  by_cases h : n = 0
  · simp [h, inversionMatrix]
  exact reflection_orthogonal h

theorem affine_gamma (n : Point 2) (r : ℝ) (v : Point 2) :
    (affine n r).U * gamma v * (affine n r).U =
      (τ n : ℂ) • gamma ((inversionMatrix n).mulVec v) := by
  by_cases h : n = 0
  · simp [h, affine, τ, inversionMatrix]
  simpa only [affine, τ, ite_eq_right h] using gamma_reflect h v

theorem regular_affine (n : Point 2) (r : ℝ) : Regular (affine n r) (τ n) := by
  refine ⟨affine_orthogonal n, ?_, 0, fun _ => 0, ?_⟩
  · intro i
    change _ = _ • gamma ((inversionMatrix n).transpose.mulVec (Pi.single i 1))
    rw [reflection_symm]
    exact affine_gamma n r _
  · intro i
    simp [affine]

theorem regular_kelvin (x : Point 2) (hx : x ≠ 0) : Regular (kelvin x) (-(radius x ^ 4)) := by
  refine ⟨reflection_orthogonal hx, ?_, ((radius x ^ 3 : ℝ) : ℂ),
    fun i => ((-(3 * x i) : ℝ) : ℂ), ?_⟩
  · intro i
    simp only [kelvin, pauli, reflection_symm, Matrix.smul_mul, Matrix.mul_smul,
      gamma_reflect hx, smul_smul]
    congr 1
    push_cast
    ring
  · intro i
    simp only [kelvin, smul_smul, ← Complex.ofReal_mul, neg_mul, Complex.ofReal_neg, neg_smul,
      sub_eq_add_neg]

end StressTensor.IsingIII.TTT.Wick.Spin
end
