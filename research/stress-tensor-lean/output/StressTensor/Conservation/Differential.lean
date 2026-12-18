module

public import StressTensor.Conservation.Polarization
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Differentiate the geometry of one pair along coordinate lines. Moving
the first insertion by t leaves the relative displacement r−t e_d. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)

/-- Dependence on the first position, in coordinates of its displacement
to the second position. -/
def relative (r : Point 2) (d : Fin 3) (t : ℝ) : Point 2 := r - t • Pi.single d 1

@[simp] theorem relative_zero (r : Point 2) (d : Fin 3) : relative r d 0 = r := by
  simp [relative]

theorem relative_coordinate (r : Point 2) (d i : Fin 3) :
    HasDerivAt (fun t => relative r d t i) (-(1 : Tensor) i d) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single d 1 : Point 2) i)).const_sub (r i)
  simpa only [relative, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul,
    Matrix.one_apply, Pi.single_apply] using h

theorem relative_radius (r : Point 2) (d : Fin 3) :
    HasDerivAt (fun t => radius (relative r d t) ^ 2) (-(2 * r d)) 0 := by
  have he (t : ℝ) : radius (relative r d t) ^ 2 =
      radius r ^ 2 - t * (2 * r d) + t ^ 2 := by
    simp only [relative, radius_sq_eq_dotProduct, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, single_dotProduct, dotProduct_single,
      Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same]
    ring
  simp_rw [he]
  have h := hasDerivAt_id' (0 : ℝ)
  simpa using (((h.mul_const (2 * r d)).const_sub (radius r ^ 2)).fun_add (h.fun_pow 2))

/-- The matrix derivative is written using the original reflection,
so the two sums in its divergence can use orthogonality directly. -/
theorem relative_reflection {r : Point 2} (hr : r ≠ 0) (d i j : Fin 3) :
    HasDerivAt (fun t => inversionMatrix (relative r d t) i j)
      (2 / radius r ^ 2 * ((1 : Tensor) i d * r j + r i * inversionMatrix r d j)) 0 := by
  have hpos := (radius_pos_of_ne r hr).ne'
  have h := (((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_div (relative_radius r d)
    (by rw [relative_zero]; exact pow_ne_zero _ hpos)).fun_mul
      ((relative_coordinate r d i).fun_mul (relative_coordinate r d j))).const_sub ((1 : Tensor) i j)
  simp only [relative_zero] at h
  simp only [inversionMatrix, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  convert h using 1
  rw [show (1 : Tensor) d j = (1 : Tensor) j d by simp [Matrix.one_apply, eq_comm]]
  field_simp
  ring

theorem relative_weight {r : Point 2} (hr : r ≠ 0) (d : Fin 3) (C : ℝ) :
    HasDerivAt (fun t => C / radius (relative r d t) ^ 6)
      (6 * C * r d / radius r ^ 8) 0 := by
  have hpos := (radius_pos_of_ne r hr).ne'
  have h := (hasDerivAt_const (0 : ℝ) C).fun_div ((relative_radius r d).fun_pow 3)
    (by rw [relative_zero]; exact pow_ne_zero _ (pow_ne_zero _ hpos))
  simp only [relative_zero, ← pow_mul, show 2 * 3 = 6 from rfl] at h
  convert h using 1
  norm_num
  field_simp
  ring

/-- The angular part of a differentiated product of reflection entries,
after factoring out the common radial weight. -/
def ttSlope (r : Point 2) (d b i j : Fin 3) : ℝ :=
  let R := inversionMatrix r
  (r i + 4 * (r d * R d i)) * R b j +
    (R d i * (1 : Tensor) b d) * r j + (R d i * R d j) * r b

theorem relative_factor {r : Point 2} (hr : r ≠ 0) (d b i j : Fin 3) (C : ℝ) :
    HasDerivAt (fun t => C / radius (relative r d t) ^ 6 *
      (inversionMatrix (relative r d t) d i * inversionMatrix (relative r d t) b j))
      (2 * C / radius r ^ 8 * ttSlope r d b i j) 0 := by
  have h := (relative_weight hr d C).fun_mul
    ((relative_reflection hr d d i).fun_mul (relative_reflection hr d b j))
  simp only [relative_zero, Matrix.one_apply_eq] at h
  have hpos := (radius_pos_of_ne r hr).ne'
  convert h using 1
  unfold ttSlope
  field_simp
  ring

end StressTensor.Conservation
end
