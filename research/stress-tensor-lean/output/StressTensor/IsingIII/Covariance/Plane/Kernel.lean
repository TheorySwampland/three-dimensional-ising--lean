module

public import StressTensor.IsingIII.Covariance.Projection
public import StressTensor.IsingIII.Covariance.Radial.Main

/-! A plane at nonzero height. Reflection preserves the norm of the
second tensor, giving an integrable radial bound for the entire slice. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Plane

open MeasureTheory Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable {t : ℝ}

/-- A plane perpendicular to the first coordinate axis. -/
def slice (t : ℝ) (p : ℝ × ℝ) : Point 2 := ![t, p.1, p.2]

theorem slice_ne (ht : t ≠ 0) (p : ℝ × ℝ) : slice t p ≠ 0 :=
  fun h => ht (congrFun h 0)

theorem slice_radius (t : ℝ) (p : ℝ × ℝ) :
    radius (slice t p) ^ 2 = t ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by
  rw [UniqueCFT.radius_sq_eq_dotProduct]
  simp [dotProduct, slice, Fin.sum_univ_three, sq]

/-- The continuum two-point kernel with coefficient one. -/
def kernel (A D : Tensor) (x : Point 2) : ℝ :=
  (radius x ^ 6)⁻¹ * contract A (transform (inversionMatrix x) D)

theorem measurable_kernel (A D : Tensor) : Measurable (kernel A D) := by
  unfold kernel
  simp only [contract, transform, Matrix.mul_apply, Matrix.transpose_apply,
    inversionMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, radius]
  fun_prop

theorem contract_bound (A D : Tensor) : |contract A D| ≤ contract A A + contract D D := by
  unfold contract
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  apply abs_le.mpr
  constructor <;> nlinarith only [sq_nonneg (A i j - D i j), sq_nonneg (A i j + D i j)]

/-- On each nonzero slice, the entire angular factor is bounded by the
same constant because inversion acts by an orthogonal reflection. -/
theorem slice_bound (A D : Tensor) (ht : t ≠ 0) (p : ℝ × ℝ) :
    ‖kernel A D (slice t p)‖ ≤ (contract A A + contract D D) * Radial.weight t 3 p := by
  have hb := contract_bound A (transform (inversionMatrix (slice t p)) D)
  rw [contract_transform (reflection_orthogonal (slice_ne ht p))] at hb
  have hr : 0 ≤ radius (slice t p) := Real.sqrt_nonneg _
  rw [kernel, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (radius (slice t p) ^ 6)⁻¹), mul_comm]
  have he : radius (slice t p) ^ 6 = (t ^ 2 + p.1 ^ 2 + p.2 ^ 2) ^ 3 := by
    rw [← slice_radius, ← pow_mul]
  rw [he, Radial.weight]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem integrable_slice (A D : Tensor) (ht : t ≠ 0) :
    Integrable (fun p => kernel A D (slice t p)) volume := by
  have hc : Continuous (slice t) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [slice] <;> fun_prop
  refine ((Radial.integrable_weight ht (show 2 ≤ 3 by decide)).const_mul
    (contract A A + contract D D)).mono' ?_ (.of_forall (slice_bound A D ht))
  exact ((measurable_kernel A D).comp hc.measurable).aestronglyMeasurable

end StressTensor.IsingIII.Covariance.Plane
end
