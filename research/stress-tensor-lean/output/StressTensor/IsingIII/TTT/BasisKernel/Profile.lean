module

public import StressTensor.IsingIII.TTT.BasisKernel.Product
public import StressTensor.IsingIII.TTT.BasisKernel.Axis
public import StressTensor.IsingIII.TTT.BasisKernel.Smooth

/-! The angular and radial derivatives at the reference pole. The third
slot is reflected and rotates in the direction opposite to the first two. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

open StressTensor.ThreePoint (scaled_radius)

variable (p q : ℝ) {d : Fin 3}

private theorem spin_orthogonal (hd : d ≠ 2) (t : ℝ) :
    (spin d t).transpose * spin d t = 1 ∧ spin d t * (spin d t).transpose = 1 := by
  have hn : t • (Pi.single d 1 : Point 2) - pole ≠ 0 := by
    intro he
    simpa [pole, hd.symm] using congrFun he 2
  rw [spin, transpose_mul, reflection_symm, reflection_symm]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inversionMatrix _) (inversionMatrix _)
        (inversionMatrix pole), reflection_sq hn, one_mul, reflection_sq pole_ne]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inversionMatrix pole),
        reflection_sq pole_ne, one_mul, reflection_sq hn]

private theorem profile_frame (hd : d ≠ 2) (A B C : Tensor) (t : ℝ) :
    profile p q A C (spherePath d t) B =
      shape p q (inversionMatrix pole) (transform (spin d (t / 2)) A)
        (transform (spin d (t / 2)) B)
        (transform (spin d (t / 2)).transpose (transform (inversionMatrix pole) C)) := by
  let Q := spin d (t / 2)
  obtain ⟨hQ, hQ'⟩ := spin_orthogonal hd (t / 2)
  have hn : Q.mulVec (spherePath d t) = pole := by
    rw [spherePath, mulVec_mulVec]
    exact (congrArg (·.mulVec pole) hQ').trans (one_mulVec pole)
  have hr : transform Q (inversionMatrix (spherePath d t)) = inversionMatrix pole := by
    rw [transform, ← reflection_rotate hQ, Matrix.mul_assoc, hQ', mul_one, hn]
  rw [profile, spherePath_radius hd, one_pow, div_one, ← shape_equiv p q hQ,
    hr, ← reflection_transport hQ, hn, transform_comp, transform_comp]
  rw [spin, transpose_mul, reflection_symm, reflection_symm, Matrix.mul_assoc]

private theorem half_deriv {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) :
    HasDerivAt (fun t : ℝ => f (t / 2)) (a / 2) 0 := by
  have hf' : HasDerivAt f a ((0 : ℝ) / 2) := by rwa [zero_div]
  simpa only [Function.comp_def, mul_one_div] using
    hf'.comp 0 ((hasDerivAt_id' (0 : ℝ)).div_const 2)

private theorem shape_neg_last (R A B C : Tensor) :
    shape p q R A B (-C) = -shape p q R A B C := by
  rw [shape_swap₂₃, ← shapeSlot_apply, map_neg, shapeSlot_apply, shape_swap₂₃]

/-- Along a unit-speed meridian, the two reflections rotate the final
test oppositely. The half-angle parameter converts the midpoint velocity
to a derivative at the unit pole. -/
theorem profile_transverse (hd : d ≠ 2) (A B C : Tensor) :
    fderiv ℝ (fun z => profile p q A C z B) pole (Pi.single d 1) =
      (evaluate p q (velocity d A) B (transform (inversionMatrix pole) C) +
       evaluate p q A (velocity d B) (transform (inversionMatrix pole) C) -
       evaluate p q A B (velocity d (transform (inversionMatrix pole) C))) / 2 := by
  have ht : HasDerivAt (spherePath d) (Pi.single d 1) 0 :=
    hasDerivAt_pi.mpr (spherePath_derivative hd)
  have hf := (profile_smooth p q A C B pole_ne).differentiableAt (by simp) |>.hasFDerivAt
  rw [← spherePath_zero d] at hf
  have he := hf.comp_hasDerivAt 0 ht
  have hs := shape_deriv p q (inversionMatrix pole) (left_derivative d A)
    (left_derivative d B) (right_derivative d (transform (inversionMatrix pole) C))
  simp only [Function.comp_def, profile_frame p q hd, spherePath_zero] at he
  have hu := he.unique (half_deriv hs)
  simpa only [spin_zero, transpose_one, transform_id, shape_neg_last, shape_axis, sub_eq_add_neg]
    using hu

/-- Along the positive ray, homogeneity of degree minus three gives
the entire longitudinal contribution. -/
theorem profile_longitudinal (A B C : Tensor) :
    fderiv ℝ (fun z => profile p q A C z B) pole pole =
      -3 * evaluate p q A B (transform (inversionMatrix pole) C) := by
  let k := evaluate p q A B (transform (inversionMatrix pole) C)
  have ht : HasDerivAt (fun t : ℝ => t • pole) pole 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const pole
  have hf := (profile_smooth p q A C B pole_ne).differentiableAt (by simp) |>.hasFDerivAt
  rw [← one_smul ℝ pole] at hf
  have he := hf.comp_hasDerivAt 1 ht
  have hr : HasDerivAt (fun t : ℝ => k / t ^ 3) (-3 * k) 1 := by
    apply ((hasDerivAt_const (1 : ℝ) k).fun_div
      ((hasDerivAt_id' (1 : ℝ)).fun_pow 3) (by norm_num)).congr_deriv
    norm_num
    ring
  simp only [Function.comp_def, one_smul] at he
  refine he.unique (hr.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht'
  rw [profile, reflection_scale ht'.ne', scaled_radius ht', pole_radius, mul_one, shape_axis]

end StressTensor.IsingIII.TTT.BasisKernel
end
