module

public import StressTensor.Primary.Frame.Derivative

/-! Differentiate the polarization in a single Cartesian matrix entry.
Each of the two indices contributes a slot rotation. The angle parameter
is half the physical angle. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial QFTInfra.Foundation StressTensor.Unitarity
open StressTensor.Primary.Frame (sum_deriv rotation)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {i j : Fin 3}

private theorem turn_axis_zero (i j k : Fin 3) (V : Fin 3 → E) :
    (∑ r, planeTurn i j 0 (axis k) r • V r) = V k := by
  have he : planeTurn i j 0 (axis k) = axis k := by simp [planeTurn, planeNormal]
  rw [he]
  simp [axis, Pi.single_apply, ite_smul]

private theorem turn_axis_derivative (hij : i < j) (k : Fin 3) (V : Fin 3 → E) :
    HasDerivAt (fun t => ∑ r, planeTurn i j t (axis k) r • V r)
      ((2 : ℝ) • slot i j k V) 0 := by
  have hd := sum_deriv hij (axis k) (fun _ => V) (fun r => (2 : ℝ) • slot i j r V) 0
    (fun r => by
      rw [neg_smul, neg_add_cancel]
      exact hasDerivAt_const 0 (V r))
  rw [turn_axis_zero] at hd
  exact hd

/-- The derivative of a rotated polarization under an arbitrary linear
reading, without any condition on its parity. -/
theorem single_derivative (U : Tensor →ₗ[ℝ] E) (hij : i < j) (k l : Fin 3) :
    HasDerivAt (fun t => U (transform (rotation i j t) (Matrix.single k l 1)))
      ((2 : ℝ) • (slot i j k (fun r => U (Matrix.single r l 1)) +
        slot i j l (fun r => U (Matrix.single k r 1)))) 0 := by
  let V (t : ℝ) (r : Fin 3) := ∑ s, planeTurn i j t (axis l) s • U (Matrix.single r s 1)
  let G (r : Fin 3) := (2 : ℝ) • (slot i j r (fun s => U (Matrix.single s l 1)) +
    slot i j l (fun s => U (Matrix.single r s 1)))
  have hv : V 0 = fun r => U (Matrix.single r l 1) :=
    funext fun r => turn_axis_zero i j l (fun s => U (Matrix.single r s 1))
  have hd := sum_deriv hij (axis k) V G 0 (fun r => by
    dsimp only [G]
    rw [hv, smul_add, neg_smul, neg_add_cancel_left]
    exact turn_axis_derivative hij l (fun s => U (Matrix.single r s 1)))
  rw [turn_axis_zero] at hd
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  have he (B : Tensor) : U B = ∑ r, ∑ s, B r s • U (Matrix.single r s 1) := by
    conv => lhs; rw [Matrix.matrix_eq_sum_single B]
    simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  dsimp only
  rw [he, transform, Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
    Primary.Frame.rotation_apply, Primary.Frame.rotation_apply]
  simp only [Matrix.vecMulVec_apply, V, Finset.smul_sum, smul_smul, axis]

end StressTensor.IsingIII.RadialSpin.Odd
end
