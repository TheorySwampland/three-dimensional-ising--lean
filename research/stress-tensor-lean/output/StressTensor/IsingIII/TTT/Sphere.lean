module

public import StressTensor.IsingIII.TTT.Velocity
public import StressTensor.IsingIII.TTT.Product

/-! Meridians of unit speed at the pole and the tangential derivative of
the normalized three-stress kernel in the finite inverted chart. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {K : Kernel} {d : Fin 3}

/-- The factor one half compensates for the doubled angle of the two reflections. -/
def spherePath (d : Fin 3) (t : ℝ) : Point 2 := (spin d (t / 2)).transpose.mulVec pole

@[simp] theorem spherePath_zero (d : Fin 3) : spherePath d 0 = pole := by
  rw [spherePath, zero_div, spin_zero, transpose_one, one_mulVec]

private theorem orthogonal_spin (hd : d ≠ 2) (t : ℝ) :
    (spin d t).transpose * spin d t = 1 := by
  have hn : t • (Pi.single d 1 : Point 2) - pole ≠ 0 := by
    intro he
    simpa [pole, hd.symm] using congrFun he 2
  rw [spin, transpose_mul, reflection_symm, reflection_symm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (inversionMatrix _) (inversionMatrix _) (inversionMatrix pole),
    reflection_sq hn, one_mul, reflection_sq pole_ne]

private theorem orthogonal_back (hd : d ≠ 2) (t : ℝ) :
    (spin d t).transpose.transpose * (spin d t).transpose = 1 := by
  rw [transpose_transpose]
  exact mul_eq_one_symm (orthogonal_spin hd t)

theorem spherePath_radius (hd : d ≠ 2) (t : ℝ) : radius (spherePath d t) = 1 := by
  rw [spherePath, radius_mulVec (orthogonal_back hd _), pole_radius]

private theorem half_derivative {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) :
    HasDerivAt (fun t : ℝ => f (t / 2)) (a / 2) 0 := by
  have hf' : HasDerivAt f a ((0 : ℝ) / 2) := by rwa [zero_div]
  simpa only [Function.comp_def, mul_one_div] using
    hf'.comp 0 ((hasDerivAt_id' (0 : ℝ)).div_const 2)

theorem spherePath_derivative (hd : d ≠ 2) (i : Fin 3) :
    HasDerivAt (fun t => spherePath d t i) ((Pi.single d 1 : Point 2) i) 0 := by
  simp only [spherePath, pole, mulVec_single_one]
  apply (half_derivative (spin_derivative d 2 i)).congr_deriv
  simp [generator, single_apply, hd, Pi.single_apply, eq_comm]
  split <;> norm_num

private theorem axis_spin (h : IsAdmissible K) (hd : d ≠ 2) (A B C : Tensor) (t : ℝ) :
    pair K ((spin d t).transpose.mulVec pole) ((2 : ℝ) • (spin d t).transpose.mulVec pole) A B C =
      axial K (transform (spin d t) A) (transform (spin d t) B)
        (transform (spin d t).transpose (transform (inversionMatrix pole) C)) := by
  have he := pair_similarity h pole_ne pole_twice pole_distinct (orthogonal_back hd t)
    zero_lt_one (transform (spin d t) A) (transform (spin d t) B) (transform (spin d t) C)
  rw [mulVec_smul, one_smul, one_smul, transform_cancel (orthogonal_spin hd t),
    transform_cancel (orthogonal_spin hd t), transform_cancel (orthogonal_spin hd t),
    axis_pair h] at he
  rw [he, transform_comp, transform_comp, spin, transpose_mul, reflection_symm,
    reflection_symm, Matrix.mul_assoc]

private theorem middle_expansion (h : IsAdmissible K) (A B C : Tensor) :
    axial K A B C = ∑ i, ∑ j, B i j * axial K A (single i j 1) C := by
  conv => lhs; rw [axial_swap₁₂ h, ← slot_apply, matrix_eq_sum_single B]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : single i j (B i j) = B i j • (single i j 1 : Tensor) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, smul_eq_mul, slot_apply, axial_swap₁₂ h]

private theorem all_derivative (h : IsAdmissible K) {P Q R : ℝ → Tensor} {P' Q' R' : Tensor}
    (hP : ∀ i j, HasDerivAt (fun t => P t i j) (P' i j) 0)
    (hQ : ∀ i j, HasDerivAt (fun t => Q t i j) (Q' i j) 0)
    (hR : ∀ i j, HasDerivAt (fun t => R t i j) (R' i j) 0) :
    HasDerivAt (fun t => axial K (P t) (Q t) (R t))
      (axial K P' (Q 0) (R 0) + axial K (P 0) Q' (R 0) + axial K (P 0) (Q 0) R') 0 := by
  have he : (fun t => axial K (P t) (Q t) (R t)) =
      fun t => ∑ i, ∑ j, Q t i j * axial K (P t) (single i j 1) (R t) :=
    funext fun t => middle_expansion h (P t) (Q t) (R t)
  rw [he, add_comm (axial K P' _ _), add_assoc, middle_expansion h (P 0) Q' (R 0),
    middle_expansion h P' (Q 0) (R 0), middle_expansion h (P 0) (Q 0) R']
  simp only [← Finset.sum_add_distrib, ← mul_add]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hQ i j).fun_mul (axial_derivative h hP hR _)

/-- Tangential derivative at the pole, with the reflected third test
transported in the reverse direction. -/
theorem angular_derivative (h : IsAdmissible K) (hd : d ≠ 2) (A B C : Tensor) :
    deriv (fun t : ℝ => pair K (spherePath d t) ((2 : ℝ) • spherePath d t) A B C) 0 =
      (axial K (velocity d A) B (transform (inversionMatrix pole) C) +
       axial K A (velocity d B) (transform (inversionMatrix pole) C) -
       axial K A B (velocity d (transform (inversionMatrix pole) C))) / 2 := by
  have he := all_derivative h (left_derivative d A) (left_derivative d B)
    (right_derivative d (transform (inversionMatrix pole) C))
  simp only [spherePath, axis_spin h hd]
  simpa only [spin_zero, transpose_one, transform_id, axial_neg₃ h, sub_eq_add_neg] using
    (half_derivative he).deriv

end StressTensor.IsingIII.TTT
end
