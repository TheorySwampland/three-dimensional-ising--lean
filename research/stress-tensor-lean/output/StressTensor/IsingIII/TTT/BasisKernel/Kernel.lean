module

public import StressTensor.IsingIII.TTT.BasisKernel.Linear
public import StressTensor.IsingIII.TTT.BasisKernel.Algebra

/-! Assembly of the polynomial and edge transports as a three-stress
kernel, multilinear in the tests even on the coincidence diagonals. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

theorem shape_add₁ (p q : ℝ) (R A D B C : Tensor) :
    shape p q R (A + D) B C = shape p q R A B C + shape p q R D B C := by
  rw [shape_swap₁₂, shape_add₂, shape_swap₁₂ p q R A B, shape_swap₁₂ p q R D B]

theorem shape_add₃ (p q : ℝ) (R A B C D : Tensor) :
    shape p q R A B (C + D) = shape p q R A B C + shape p q R A B D := by
  rw [shape_swap₂₃, shape_add₂, shape_swap₂₃ p q R A B C, shape_swap₂₃ p q R A B D]

theorem shape_smul₁ (p q r : ℝ) (R A B C : Tensor) :
    shape p q R (r • A) B C = r * shape p q R A B C := by
  rw [shape_swap₁₂, shape_smul₂, shape_swap₁₂]

theorem shape_smul₃ (p q r : ℝ) (R A B C : Tensor) :
    shape p q R A B (r • C) = r * shape p q R A B C := by
  rw [shape_swap₂₃, shape_smul₂, shape_swap₂₃]

/-- The two-amplitude kernel on the entire configuration space.
Division by the distance weight assigns zero on coincident triples. -/
def kernel (p q : ℝ) : Kernel := fun x => {
  toFun A := value p q (x 0) (x 1) (x 2) (A 0) (A 1) (A 2)
  map_update_add' := by
    let original : DecidableEq (Fin 3) := inferInstance
    intro inst A i B D
    have he : inst = original := Subsingleton.elim _ _
    subst inst
    fin_cases i <;> simp [value, transform_add, shape_add₁, shape_add₂, shape_add₃, add_div]
  map_update_smul' := by
    let original : DecidableEq (Fin 3) := inferInstance
    intro inst A i r B
    have he : inst = original := Subsingleton.elim _ _
    subst inst
    fin_cases i <;>
      simp [value, transform_smul, shape_smul₁, shape_smul₂, shape_smul₃, mul_div_assoc]
}

theorem kernel_apply (p q : ℝ) (x : Config 2 3) (A : Fin 3 → Tensor) :
    kernel p q x A = value p q (x 0) (x 1) (x 2) (A 0) (A 1) (A 2) := rfl

private theorem reflection_one (u : Point 2) : transform (inversionMatrix u) 1 = 1 := by
  by_cases hu : u = 0
  · simp [hu, inversionMatrix, transform]
  exact transform_one (reflection_orthogonal hu)

private theorem loop_one (u x y : Point 2) : transform (loop u x y) 1 = 1 := by
  rw [loop, ← transform_comp, ← transform_comp, reflection_one, reflection_one, reflection_one]

private theorem shape_first_transpose (p q : ℝ) (R A B C : Tensor) :
    shape p q R A.transpose B C = shape p q R A B C := by
  rw [shape_swap₁₂, shape_middle_transpose, shape_swap₁₂]

private theorem shape_last_transpose (p q : ℝ) (R A B C : Tensor) :
    shape p q R A B C.transpose = shape p q R A B C := by
  rw [shape_swap₂₃, shape_middle_transpose, shape_swap₂₃]

private theorem shape_first_one (p q : ℝ) (R B C : Tensor) : shape p q R 1 B C = 0 := by
  rw [shape_swap₁₂, shape_middle_one]

private theorem shape_last_one (p q : ℝ) (R A B : Tensor) : shape p q R A B 1 = 0 := by
  rw [shape_swap₂₃, shape_middle_one]

theorem kernel_symmetricTraceless (p q : ℝ) (x : Config 2 3) (A : Fin 3 → Tensor) (i : Fin 3) :
    kernel p q x (Function.update A i (A i).transpose) = kernel p q x A ∧
      kernel p q x (Function.update A i 1) = 0 := by
  fin_cases i <;>
    simp [kernel_apply, value, transform_transpose, reflection_one, loop_one,
      shape_first_transpose, shape_middle_transpose, shape_last_transpose, shape_first_one,
      shape_middle_one, shape_last_one]

end StressTensor.IsingIII.TTT.BasisKernel
end
