module

public import StressTensor.IsingIII.Covariance.Plane.Expansion
public import StressTensor.IsingIII.Covariance.Plane.Orbit

/-! Angular moments on a transverse plane. Four quarter-turns remove
the odd and mixed terms. The second four directions interchange the
two trace-free quadratic harmonics. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Plane

open MeasureTheory Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {A D : Tensor}

/-- Squared radius in the transverse plane. -/
def planeSq (p : ℝ × ℝ) := p.1 ^ 2 + p.2 ^ 2

/-- Longitudinal row pairing of the two tests. -/
def longitudinal (A D : Tensor) :=
  A 0 0 * D 0 0 + A 0 1 * D 0 1 + A 0 2 * D 0 2

/-- Product of the two axial coordinates. -/
def axialProduct (A D : Tensor) := A 0 0 * D 0 0

/-- Quadratic harmonic of the trace-free transverse block. -/
def harmonic (A : Tensor) (p : ℝ × ℝ) :=
  (A 1 1 - A 2 2) / 2 * (p.1 ^ 2 - p.2 ^ 2) + A 1 2 * (2 * p.1 * p.2)

theorem planeSq_diagonal (p : ℝ × ℝ) : planeSq (Plane.diagonal p) = planeSq p := by
  simp only [planeSq, Plane.diagonal, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem quarter_quadratic (hA : A.IsSymm) (hD : D.IsSymm) (t : ℝ) (p : ℝ × ℝ) :
    quarter (fun q => quadratic A D (slice t q)) p =
      t ^ 2 * longitudinal A D + planeSq p / 2 * (contract A D - longitudinal A D) := by
  simp [quarter, quadratic, slice, planeSq, longitudinal, contract, mulVec, dotProduct,
    Fin.sum_univ_three, hA.apply 0 1, hA.apply 0 2, hD.apply 0 1, hD.apply 0 2]
  ring

theorem average_quadratic (hA : A.IsSymm) (hD : D.IsSymm) (t : ℝ) (p : ℝ × ℝ) :
    average (fun q => quadratic A D (slice t q)) p =
      t ^ 2 * longitudinal A D + planeSq p / 2 * (contract A D - longitudinal A D) := by
  rw [average, quarter_quadratic hA hD, quarter_quadratic hA hD, planeSq_diagonal]
  ring

theorem last_diagonal (ht : A.trace = 0) : A 2 2 = -(A 0 0 + A 1 1) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at ht
  linarith only [ht]

/-- A quarter-turn changes the sign of each second harmonic, leaving
its product as the only angular term besides the radial terms. -/
theorem quarter_quartic (hA : A.IsSymm) (htA : A.trace = 0)
    (hD : D.IsSymm) (htD : D.trace = 0) (t : ℝ) (p : ℝ × ℝ) :
    quarter (fun q => quartic A D (slice t q)) p =
      axialProduct A D * (t ^ 2 - planeSq p / 2) ^ 2 +
        2 * t ^ 2 * planeSq p * (longitudinal A D - axialProduct A D) +
        harmonic A p * harmonic D p := by
  simp [quarter, quartic, slice, planeSq, longitudinal, axialProduct, harmonic, mulVec,
    dotProduct, Fin.sum_univ_three, hA.apply 0 1, hA.apply 0 2, hA.apply 1 2,
    hD.apply 0 1, hD.apply 0 2, hD.apply 1 2, last_diagonal htA, last_diagonal htD]
  ring

theorem harmonic_diagonal (A : Tensor) (p : ℝ × ℝ) :
    harmonic A (Plane.diagonal p) =
      -(A 1 1 - A 2 2) / 2 * (2 * p.1 * p.2) + A 1 2 * (p.1 ^ 2 - p.2 ^ 2) := by
  have h : (Real.sqrt 2 / 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hm : 2 * (Plane.diagonal p).1 * (Plane.diagonal p).2 = p.1 ^ 2 - p.2 ^ 2 := by
    calc
      _ = 2 * (Real.sqrt 2 / 2) ^ 2 * (p.1 - p.2) * (p.1 + p.2) := by
        simp only [Plane.diagonal]
        ring
      _ = _ := by rw [h]; ring
  rw [harmonic, hm]
  simp only [Plane.diagonal, mul_pow, h]
  ring

theorem harmonic_pair (hA : A.IsSymm) (htA : A.trace = 0)
    (hD : D.IsSymm) (htD : D.trace = 0) (p : ℝ × ℝ) :
    (harmonic A p * harmonic D p +
      harmonic A (Plane.diagonal p) * harmonic D (Plane.diagonal p)) / 2 =
      planeSq p ^ 2 / 4 * (contract A D - 2 * longitudinal A D + axialProduct A D / 2) := by
  rw [harmonic_diagonal, harmonic_diagonal]
  simp only [harmonic, planeSq, longitudinal, axialProduct, contract, Fin.sum_univ_three,
    hA.apply 0 1, hA.apply 0 2, hA.apply 1 2, hD.apply 0 1, hD.apply 0 2, hD.apply 1 2,
    last_diagonal htA, last_diagonal htD]
  ring

/-- The fourth angular moment depends on just three scalar pairings. -/
theorem average_quartic (hA : A.IsSymm) (htA : A.trace = 0)
    (hD : D.IsSymm) (htD : D.trace = 0) (t : ℝ) (p : ℝ × ℝ) :
    average (fun q => quartic A D (slice t q)) p =
      axialProduct A D * (t ^ 2 - planeSq p / 2) ^ 2 +
        2 * t ^ 2 * planeSq p * (longitudinal A D - axialProduct A D) +
        planeSq p ^ 2 / 4 * (contract A D - 2 * longitudinal A D + axialProduct A D / 2) := by
  rw [average, quarter_quartic hA htA hD htD, quarter_quartic hA htA hD htD, planeSq_diagonal,
    ← harmonic_pair hA htA hD htD]
  ring

end StressTensor.IsingIII.Covariance.Plane
end
