module

public import StressTensor.IsingIII.TTT.BasisKernel.Basic

/-! The reflection about the third axis splits every test into its
scalar, transverse vector and transverse trace-free block. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint

theorem proj_axis : proj (inversionMatrix pole) = diagonal ![0, 0, 1] := by
  rw [proj, pole_reflection]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply, Matrix.one_apply]

theorem plane_axis : plane (inversionMatrix pole) = diagonal ![1, 1, 0] := by
  rw [plane, proj_axis]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply, Matrix.one_apply]

theorem scalar_axis (A : Tensor) : scalar (inversionMatrix pole) A = (polar A).a := by
  rw [scalar, proj_axis]
  norm_num [contract, Fin.sum_univ_three, diagonal_apply, st, Polar.tensor]

theorem vector_axis (A : Tensor) : vector (inversionMatrix pole) A =
    !![0, 0, (polar A).x; 0, 0, (polar A).y; 0, 0, 0] := by
  rw [vector, plane_axis, proj_axis]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> norm_num [st, Polar.tensor]

theorem block_axis (A : Tensor) : block (inversionMatrix pole) A =
    !![(polar A).p, (polar A).q, 0; (polar A).q, -(polar A).p, 0; 0, 0, 0] := by
  rw [block, plane_axis, scalar_axis]
  ext i j
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> norm_num [st, Polar.tensor, diagonal_apply]

theorem vectorPair_axis (B C : Tensor) :
    vectorPair (inversionMatrix pole) B C = (polar B).dot (polar C) := by
  rw [vectorPair, vector_axis, vector_axis]
  norm_num [contract, Fin.sum_univ_three, Polar.dot]

theorem blockPair_axis (B C : Tensor) :
    blockPair (inversionMatrix pole) B C = (polar B).pair (polar C) := by
  rw [blockPair, block_axis, block_axis]
  norm_num [contract, Fin.sum_univ_three, Polar.pair]
  ring

theorem mixed_axis (A B C : Tensor) :
    mixed (inversionMatrix pole) A B C = (polar A).sandwich (polar B) (polar C) := by
  rw [mixed, vector_axis, vector_axis, block_axis]
  norm_num [contract, Fin.sum_univ_three, Matrix.mul_apply, Polar.sandwich]
  ring

/-- The intrinsic contraction formula reproduces the two-reading
polynomial on the reference axis. -/
theorem shape_axis (p q : ℝ) (A B C : Tensor) :
    shape p q (inversionMatrix pole) A B C = evaluate p q A B C := by
  simp only [shape, scalar_axis, vectorPair_axis, blockPair_axis, mixed_axis, evaluate, form]

private theorem end_reflection : inversionMatrix (-pole - pole) = inversionMatrix pole := by
  rw [show -pole - pole = (-2 : ℝ) • pole by rw [neg_smul, two_smul]; abel,
    reflection_scale (by norm_num : (-2 : ℝ) ≠ 0)]

private theorem negative_reflection : inversionMatrix (-pole) = inversionMatrix pole := by
  rw [← neg_one_smul ℝ, reflection_scale (by norm_num : (-1 : ℝ) ≠ 0)]

theorem loop_axis : loop (-pole) 0 pole = inversionMatrix pole := by
  rw [loop, zero_sub, zero_sub, neg_neg, negative_reflection, end_reflection, reflection_sq pole_ne,
    Matrix.one_mul]

/-- The geometric weight and the three coincident reflection factors
cancel in the normalized axial reading. -/
theorem value_axis (p q : ℝ) (A B C : Tensor) :
    8 * (4 * Real.pi) ^ 3 * value p q (-pole) 0 pole A B C = evaluate p q A B C := by
  have hf (P : Polar) : P.flip.flip = P := by simp [Polar.flip]
  rw [value, weight_pole, mul_div_cancel₀ _ (by positivity), loop_axis, end_reflection, zero_sub,
    negative_reflection, shape_axis, evaluate, polar_flip, polar_flip, polar_flip, form_flip, hf]
  rfl

end StressTensor.IsingIII.TTT.BasisKernel
end
