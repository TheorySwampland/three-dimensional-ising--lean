module

public import StressTensor.IsingIII.Covariance.Plane.Reduction

/-! The transverse integral of the vacuum two-point function is the
transverse traceless pairing with coefficient π/4 at unit height. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Plane

open MeasureTheory Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {A D : Tensor} {t : ℝ}

/-- The three radial coefficients combine to the longitudinal subtraction
appearing in the transverse traceless projector. -/
theorem integral_profile (ht : t ≠ 0) (S L P : ℝ) :
    (∫ p, profile t S L P p) = Real.pi / (4 * t ^ 4) * (S - 2 * L + P / 2) := by
  have h₃ := (Radial.integrable_weight ht (show 2 ≤ 3 by decide)).const_mul (3 * P / 2)
  have h₄ := (Radial.integrable_weight ht (show 2 ≤ 4 by decide)).const_mul
    ((6 * L - 15 * P) * t ^ 2)
  have h₅ := (Radial.integrable_weight ht (show 2 ≤ 5 by decide)).const_mul
    ((S - 10 * L + 35 * P / 2) * t ^ 4)
  have h₃₄ := h₃.add h₄
  simp only [Pi.add_def] at h₃₄
  unfold profile
  rw [integral_add h₃₄ h₅, integral_add h₃ h₄,
    integral_const_mul, integral_const_mul, integral_const_mul,
    Radial.integral_weight ht (show 2 ≤ 3 by decide),
    Radial.integral_weight ht (show 2 ≤ 4 by decide),
    Radial.integral_weight ht (show 2 ≤ 5 by decide)]
  norm_num
  field_simp
  ring

/-- The complete transverse plane integral at either sign of the height. -/
theorem integral_slice (ht : t ≠ 0) (hA : A.IsSymm) (htA : A.trace = 0)
    (hD : D.IsSymm) (htD : D.trace = 0) :
    (∫ p : ℝ × ℝ, kernel A D (slice t p)) =
      Real.pi / (4 * t ^ 4) * contract A (tt axis D) := by
  rw [← integral_average (integrable_slice A D ht),
    funext (average_eq_profile ht hA htA hD htD), integral_profile ht, tt_axis hA htA hD htD]
  rfl

/-- Restoring the stress coefficient leaves the polarization unchanged. -/
theorem integral_plane (C : ℝ) (ht : t ≠ 0) (hA : A.IsSymm) (htA : A.trace = 0)
    (hD : D.IsSymm) (htD : D.trace = 0) :
    (∫ p : ℝ × ℝ, C / radius (slice t p) ^ 6 *
        contract A (transform (inversionMatrix (slice t p)) D)) =
      Real.pi * C / (4 * t ^ 4) * contract A (tt axis D) := by
  have he (x : Point 2) : C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) =
      C * kernel A D x := by rw [kernel, div_eq_mul_inv, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, integral_slice ht hA htA hD htD]
  ring

end StressTensor.IsingIII.Covariance.Plane
end
