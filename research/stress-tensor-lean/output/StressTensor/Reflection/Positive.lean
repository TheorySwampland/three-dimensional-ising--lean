module

public import StressTensor.Reflection.Anchor
public import StressTensor.Reflection.Gram
import StressTensor.TwoPoint.Geometry

/-! Strict positivity of the stress two-point coefficient. A diagonal
stress at time 1 has a nonzero reflected pairing with two spins at times
1 and 2. Its reflected squared norm must therefore be strictly positive. -/

@[expose] public section
noncomputable section
namespace StressTensor

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.OsterwalderSchraderAxiom (timeReflection timeReflectionN)
open TwoPoint (axis)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C Δ : ℝ}

namespace Reflection

private def back : Point 2 := timeReflection 2 axis

private def later : Point 2 := ![2, 0, 0]

private def polarization : Tensor := Matrix.diagonal ![1, -1, 0]

private theorem time_ne : back ≠ axis ∧ back ≠ later ∧ axis ≠ later := by
  refine ⟨?_, ?_, ?_⟩ <;> intro he <;> have e := congrFun he 0 <;>
    norm_num [back, timeReflection, axis, later] at e

private def stress : PositiveWord where
  k := 1
  m := 0
  x := ![axis]
  y := Fin.elim0
  polarization := ![polarization]
  separated := separated_iff.mpr ⟨Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, fun _ i => Fin.elim0 i⟩
  stressTime i := by fin_cases i; exact zero_lt_one
  magneticTime i := Fin.elim0 i

private def magnetic : PositiveWord where
  k := 0
  m := 2
  x := Fin.elim0
  y := ![axis, later]
  polarization := Fin.elim0
  separated := by
    refine separated_iff.mpr ⟨Function.injective_of_subsingleton _, ?_, fun i => Fin.elim0 i⟩
    intro i j h
    have he := time_ne.2.2
    fin_cases i <;> fin_cases j <;> simp_all
  stressTime i := Fin.elim0 i
  magneticTime i := by fin_cases i <;> norm_num [axis, later]

private theorem polarization_contract (B : Tensor) :
    contract polarization B = B 0 0 - B 1 1 := by
  simp [contract, polarization, Matrix.diagonal_apply, Fin.sum_univ_three, sub_eq_add_neg]

private theorem polarization_mirror :
    transform (Matrix.diagonal timeSign) polarization = polarization := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transform, polarization, timeSign, Matrix.diagonal_apply]

private theorem polarization_norm : contract polarization polarization = 2 := by
  rw [polarization_contract]
  norm_num [polarization]

private theorem short_ray : axis - back = ![2, 0, 0] := by
  funext i
  rw [Pi.sub_apply]
  fin_cases i <;> norm_num [axis, back, timeReflection]

private theorem long_ray : later - back = ![3, 0, 0] := by
  funext i
  rw [Pi.sub_apply]
  fin_cases i <;> norm_num [later, axis, back, timeReflection]

private theorem three_contract :
    contract polarization (threePointTensor back axis later) = 1 := by
  rw [polarization_contract]
  norm_num [threePointTensor, short_ray, long_ray, UniqueCFT.radius_sq_eq_dotProduct, dotProduct, Fin.sum_univ_succ,
    Matrix.vecMulVec_apply, Matrix.one_apply]

private theorem radius_pair : radius (axis - back) = 2 := by
  rw [short_ray]
  norm_num [radius, Fin.sum_univ_succ, Real.sqrt_eq_iff_mul_self_eq]

private theorem inversion_pair : inversionMatrix (axis - back) = Matrix.diagonal timeSign := by
  rw [inversionMatrix, radius_pair, short_ray]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [timeSign, Matrix.vecMulVec_apply, Matrix.one_apply,
      Matrix.diagonal_apply]

private theorem stress_pair (K : MixedKernel) :
    reflectedPairing K stress stress =
      K 2 0 ![back, axis] Fin.elim0 ![polarization, polarization] := by
  have hx : Fin.append (timeReflectionN 2 ![axis]) ![axis] = ![back, axis] := by
    funext i
    fin_cases i <;> rfl
  have hy : Fin.append (timeReflectionN 2 (Fin.elim0 : Config 2 0)) (Fin.elim0 : Config 2 0) =
      (Fin.elim0 : Config 2 0) := funext fun i => Fin.elim0 i
  have hA : Fin.append (fun i : Fin 1 => transform (Matrix.diagonal timeSign)
      (![polarization] i)) ![polarization] = ![polarization, polarization] := by
    funext i
    fin_cases i
    · exact polarization_mirror
    · rfl
  rw [← hx, ← hy, ← hA]
  rfl

private theorem magnetic_pair (K : MixedKernel) :
    reflectedPairing K stress magnetic =
      K 1 2 ![back] ![axis, later] ![polarization] := by
  have hx : Fin.append (timeReflectionN 2 ![axis]) (Fin.elim0 : Config 2 0) = ![back] := by
    funext i
    fin_cases i
    rfl
  have hy : Fin.append (timeReflectionN 2 (Fin.elim0 : Config 2 0)) ![axis, later] =
      ![axis, later] := by
    funext i
    fin_cases i <;> rfl
  have hA : Fin.append (fun i : Fin 1 => transform (Matrix.diagonal timeSign)
      (![polarization] i)) (Fin.elim0 : Fin 0 → Tensor) = ![polarization] := by
    funext i
    fin_cases i
    exact polarization_mirror
  rw [← hx, ← hy, ← hA]
  rfl

private theorem magnetic_nonzero (h3 : HasMagneticThreePoint Δ K) (hd : 0 < Δ) :
    reflectedPairing K stress magnetic ≠ 0 := by
  obtain ⟨hx, hy, hxy⟩ := time_ne
  rw [magnetic_pair, h3 _ _ _ hx hy hxy, three_contract, mul_one]
  have h₁ := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr hx)
  have h₂ := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr hy)
  have h₃ := UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr hxy)
  exact (mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity))
    (div_pos (Real.rpow_pos_of_pos h₃ _) (mul_pos (pow_pos h₁ 3) (pow_pos h₂ 3)))).ne

private theorem stress_norm (h : HasSeparatedLimit ν z ℓ K)
    (htt : HasStressTwoPoint ν z ℓ C K) :
    reflectedPairing K stress stress = C / 32 := by
  have hs : polarization.IsSymm := Matrix.diagonal_transpose _
  have ht : polarization.trace = 0 := by
    norm_num [polarization, Matrix.trace, Fin.sum_univ_three]
  rw [stress_pair, stress_two_point_pair h htt time_ne.1 hs ht hs ht, radius_pair,
    inversion_pair, polarization_mirror, polarization_norm]
  ring

end Reflection

/-- The sign follows from the given three-point coefficient and a nonzero
mixed reflection pairing. No spectrum or radial reconstruction is needed. -/
theorem stress_coefficient_pos (h : HasSeparatedLimit ν z ℓ K)
    (htt : HasStressTwoPoint ν z ℓ C K) (h3 : HasMagneticThreePoint Δ K) (hd : 0 < Δ) :
    0 < C := by
  have hp := reflected_pairing_pos h (Reflection.magnetic_nonzero h3 hd)
  rw [Reflection.stress_norm h htt] at hp
  linarith

end StressTensor
end
