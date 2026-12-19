module

public import StressTensor.IsingIII.Covariance.Plane.Angular

/-! Reduction of the averaged tensor contraction to three radial
integrals. All angular terms are evaluated before the radial integral. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Plane

open MeasureTheory Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {A D : Tensor} {t : ℝ}

theorem weight_congr (t : ℝ) (n : ℕ) {p q : ℝ × ℝ} (h : planeSq p = planeSq q) :
    Radial.weight t n p = Radial.weight t n q := by
  unfold planeSq at h
  simp only [Radial.weight, add_assoc, h]

theorem quarter_kernel (hA : A.IsSymm) (hD : D.IsSymm) (t : ℝ) (p : ℝ × ℝ) :
    quarter (fun q => kernel A D (slice t q)) p =
      contract A D * Radial.weight t 3 p -
        4 * quarter (fun q => quadratic A D (slice t q)) p * Radial.weight t 4 p +
        4 * quarter (fun q => quartic A D (slice t q)) p * Radial.weight t 5 p := by
  have h₁ (n : ℕ) : Radial.weight t n (-p.2, p.1) = Radial.weight t n p :=
    weight_congr t n (by simp [planeSq, add_comm])
  have h₂ (n : ℕ) : Radial.weight t n (-p.1, -p.2) = Radial.weight t n p :=
    weight_congr t n (by simp [planeSq])
  have h₃ (n : ℕ) : Radial.weight t n (p.2, -p.1) = Radial.weight t n p :=
    weight_congr t n (by simp [planeSq, add_comm])
  simp only [quarter, kernel_expansion hA hD, h₁, h₂, h₃, Prod.mk.eta]
  ring

theorem average_kernel (hA : A.IsSymm) (hD : D.IsSymm) (t : ℝ) (p : ℝ × ℝ) :
    average (fun q => kernel A D (slice t q)) p =
      contract A D * Radial.weight t 3 p -
        4 * average (fun q => quadratic A D (slice t q)) p * Radial.weight t 4 p +
        4 * average (fun q => quartic A D (slice t q)) p * Radial.weight t 5 p := by
  have he (n : ℕ) := weight_congr t n (planeSq_diagonal p)
  simp only [average, quarter_kernel hA hD, he]
  ring

/-- Three radial powers. The scalar coefficients are the full pairing,
the longitudinal row pairing and the product of the axial entries. -/
def profile (t S L P : ℝ) (p : ℝ × ℝ) : ℝ :=
  (3 * P / 2) * Radial.weight t 3 p +
    ((6 * L - 15 * P) * t ^ 2) * Radial.weight t 4 p +
    ((S - 10 * L + 35 * P / 2) * t ^ 4) * Radial.weight t 5 p

theorem average_eq_profile (ht : t ≠ 0) (hA : A.IsSymm) (htA : A.trace = 0)
    (hD : D.IsSymm) (htD : D.trace = 0) (p : ℝ × ℝ) :
    average (fun q => kernel A D (slice t q)) p =
      profile t (contract A D) (longitudinal A D) (axialProduct A D) p := by
  rw [average_kernel hA hD, average_quadratic hA hD, average_quartic hA htA hD htD, profile]
  have hr : 0 ≤ planeSq p := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hw (n : ℕ) : Radial.weight t n p = ((t ^ 2 + planeSq p) ^ n)⁻¹ := by
    rw [Radial.weight, add_assoc, planeSq]
  have hp : 0 < t ^ 2 + planeSq p := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) hr
  simp only [hw]
  field_simp
  ring

end StressTensor.IsingIII.Covariance.Plane
end
