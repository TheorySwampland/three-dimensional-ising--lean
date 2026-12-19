module

public import StressTensor.IsingIII.Covariance.Wave
public import StressTensor.IsingIII.Covariance.Plane.Main
public import StressTensor.IsingIII.Covariance.Scalar.Main
import StressTensor.IsingIII.Covariance.Plane.Fubini
import UniqueCFT.Analysis.HarmonicProfile

/-! The continuum Fourier integral after local subtraction. Slicing
orthogonally to the momentum gives a transverse factor π/4 and the
full real line contributes π/6 times the cubed frequency. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open Matrix StressTensor.TwoPoint

variable {A D Q : Tensor} {k : Point 2} {r : ℝ}

/-- The subtracted continuum integral is absolutely convergent for
arbitrary polarizations independently of any lattice realization. -/
theorem integrable_wave (A D : Tensor) (k : Point 2) :
    Integrable (fun x => Plane.kernel A D x * wave k x) volume := by
  obtain ⟨M, hM, hm⟩ := wave_bound k
  let B := contract A A + contract D D
  have hB : 0 ≤ B := (abs_nonneg _).trans (Plane.contract_bound A D)
  refine (integrable_majorant.const_mul (B * M)).mono'
    (((Plane.measurable_kernel A D).mul (continuous_wave k).measurable).aestronglyMeasurable) ?_
  filter_upwards [volume.ae_ne (0 : Point 2)] with x hx
  have hr := UniqueCFT.radius_pos_of_ne x hx
  have hb := Plane.contract_bound A (transform (inversionMatrix x) D)
  rw [contract_transform (reflection_orthogonal hx)] at hb
  rw [Real.norm_eq_abs, Plane.kernel, abs_mul, abs_mul, abs_of_pos (by positivity :
    0 < (radius x ^ 6)⁻¹)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) (hm x) (abs_nonneg _)
    (mul_nonneg (by positivity) hB)).trans ?_
  calc
    _ = B * M * (min (radius x ^ 4) (1 + radius x ^ 2) / radius x ^ 6) := by
      unfold B
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_majorant hx hr.le le_rfl (UniqueCFT.norm_le_euclidean_radius x)) (by positivity)

/-- At axial momentum the wave is constant on every transverse plane.
The singular slice at height zero has measure zero. -/
theorem integral_axial (hr : 0 < r) (hA : A.IsSymm) (htA : A.trace = 0)
    (hD : D.IsSymm) (htD : D.trace = 0) :
    (∫ x, Plane.kernel A D x * wave (r • axis) x) =
      Real.pi ^ 2 * r ^ 3 / 24 * contract A (tt axis D) := by
  rw [Plane.integral_slices (integrable_wave A D _)]
  let c := Real.pi / 4 * contract A (tt axis D)
  calc
    _ = ∫ t : ℝ, c * ((Real.cos (r * t) - 1 + (r * t) ^ 2 / 2) / t ^ 4) := by
      refine integral_congr_ae ?_
      filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
      change (∫ p, Plane.kernel A D (Plane.slice t p) * wave (r • axis) (Plane.slice t p)) = _
      have he (p : ℝ × ℝ) : wave (r • axis) (Plane.slice t p) =
          Real.cos (r * t) - 1 + (r * t) ^ 2 / 2 := by
        rw [wave, smul_dotProduct, smul_eq_mul, axis_dot]
        rfl
      simp_rw [he]
      rw [integral_mul_const, Plane.integral_slice ht hA htA hD htD]
      unfold c
      ring
    _ = _ := by
      rw [integral_const_mul, Scalar.integral_cosine hr]
      unfold c
      ring

theorem wave_rotate (hQ : Q.transpose * Q = 1) (k x : Point 2) :
    wave (Q *ᵥ k) (Q *ᵥ x) = wave k x := by
  rw [wave, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec, wave]

theorem kernel_rotate (hQ : Q.transpose * Q = 1) (A D : Tensor) (x : Point 2) :
    Plane.kernel (transform Q A) (transform Q D) (Q *ᵥ x) = Plane.kernel A D x := by
  rw [Plane.kernel, radius_mulVec hQ, reflection_transport hQ, contract_transform hQ, Plane.kernel]

/-- Rotate the momentum and both polarizations together. -/
theorem integral_rotated_axis (hQ : Q.transpose * Q = 1) (hr : 0 < r)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0) :
    (∫ x, Plane.kernel (transform Q A) (transform Q D) x * wave (Q *ᵥ (r • axis)) x) =
      Real.pi ^ 2 * r ^ 3 / 24 * contract (transform Q A) (tt (Q *ᵥ (r • axis)) (transform Q D)) := by
  rw [← Plane.integral_rotate hQ, tt_rotate hQ, tt_scale hr.ne', contract_transform hQ]
  simp only [kernel_rotate hQ, wave_rotate hQ]
  exact integral_axial hr hA htA hD htD

/-- Continuous subtracted Fourier response at any nonzero momentum. -/
theorem integral_wave (hk : k ≠ 0) (hA : A.IsSymm) (htA : A.trace = 0)
    (hD : D.IsSymm) (htD : D.trace = 0) :
    (∫ x, Plane.kernel A D x * wave k x) =
      Real.pi ^ 2 * radius k ^ 3 / 24 * contract A (tt k D) := by
  obtain ⟨Q, hQ, hdir⟩ := UniqueCFT.exists_orthogonal_direction axis_radius hk
  have hQt : Q.transpose.transpose * Q.transpose = 1 := by
    rw [transpose_transpose, mul_eq_one_comm.mp hQ]
  have he (B : Tensor) : transform Q (transform Q.transpose B) = B := by
    rw [transform_comp, mul_eq_one_comm.mp hQ, transform_id]
  have hi := integral_rotated_axis hQ (UniqueCFT.radius_pos_of_ne k hk)
    (transform_symm Q.transpose hA) ((transform_trace hQt A).trans htA)
    (transform_symm Q.transpose hD) ((transform_trace hQt D).trans htD)
  simpa only [he, mulVec_smul, hdir] using hi

end StressTensor.IsingIII.Covariance
