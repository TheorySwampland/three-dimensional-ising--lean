module

public import StressTensor.IsingIII.TTT.BasisKernel.Algebra
public import StressTensor.IsingIII.TTT.BasisKernel.Linear

/-! Entrywise differentiation of the polynomial in all three matrix
arguments, using the middle-slot linear map and permutation symmetry. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

variable (p q : ℝ) (R : Tensor) {A B C : ℝ → Tensor} {A' B' C' : Tensor}

private theorem middle_expansion (U V W : Tensor) :
    shape p q R U V W = ∑ i, ∑ j, V i j * shape p q R U (single i j 1) W := by
  conv => lhs; rw [← shapeSlot_apply, matrix_eq_sum_single V]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : single i j (V i j) = V i j • (single i j 1 : Tensor) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, smul_eq_mul, shapeSlot_apply]

private theorem left_expansion (U V W : Tensor) :
    shape p q R U V W = ∑ i, ∑ j, U i j * shape p q R (single i j 1) V W := by
  rw [shape_swap₁₂, middle_expansion]
  simp only [shape_swap₁₂ p q R _ V]

private theorem right_deriv (hC : ∀ i j, HasDerivAt (fun t => C t i j) (C' i j) 0)
    (U V : Tensor) :
    HasDerivAt (fun t => shape p q R U V (C t)) (shape p q R U V C') 0 := by
  have he (W : Tensor) : shape p q R U V W =
      ∑ i, ∑ j, W i j * shape p q R U (single i j 1) V :=
    (shape_swap₂₃ p q R U W V).trans (middle_expansion p q R U W V)
  simp only [he]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hC i j).mul_const _

private theorem endpoint_deriv (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) 0)
    (hC : ∀ i j, HasDerivAt (fun t => C t i j) (C' i j) 0) (V : Tensor) :
    HasDerivAt (fun t => shape p q R (A t) V (C t))
      (shape p q R A' V (C 0) + shape p q R (A 0) V C') 0 := by
  rw [show (fun t => shape p q R (A t) V (C t)) =
        fun t => ∑ i, ∑ j, A t i j * shape p q R (single i j 1) V (C t) from
      funext fun t => left_expansion p q R _ _ _,
    left_expansion p q R A', left_expansion p q R (A 0), ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hA i j).fun_mul (right_deriv p q R hC _ V)

/-- Each of the three tests is varied separately in the same fixed frame. -/
theorem shape_deriv (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) 0)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) 0)
    (hC : ∀ i j, HasDerivAt (fun t => C t i j) (C' i j) 0) :
    HasDerivAt (fun t => shape p q R (A t) (B t) (C t))
      (shape p q R A' (B 0) (C 0) + shape p q R (A 0) B' (C 0) +
        shape p q R (A 0) (B 0) C') 0 := by
  rw [show (fun t => shape p q R (A t) (B t) (C t)) =
        fun t => ∑ i, ∑ j, B t i j * shape p q R (A t) (single i j 1) (C t) from
      funext fun t => middle_expansion p q R _ _ _,
    add_comm (shape p q R A' _ _), add_assoc, middle_expansion p q R (A 0) B',
    middle_expansion p q R A' (B 0), middle_expansion p q R (A 0) (B 0)]
  simp only [← Finset.sum_add_distrib, ← mul_add]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hB i j).fun_mul (endpoint_deriv p q R hA hC _)

end StressTensor.IsingIII.TTT.BasisKernel
end
