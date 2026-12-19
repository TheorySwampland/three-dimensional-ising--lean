module

public import StressTensor.IsingIII.TTT.Coefficient

/-! Splitting the trilinear form twice by parity leaves only the
scalar-scalar-scalar, scalar-vector-vector, scalar-spin-two-spin-two
and spin-two-vector-vector contractions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

variable {K : Kernel}

def Polar.scalar (A : Polar) : Tensor := A.a • longitudinal

def Polar.vector (A : Polar) : Tensor := A.x • tiltX + A.y • tiltY

def Polar.quad (A : Polar) : Tensor := A.p • transverse + A.q • shear

def Polar.even (A : Polar) : Tensor := A.scalar + A.quad

theorem Polar.split (A : Polar) : A.tensor = A.even + A.vector := by
  rw [A.expand, even, scalar, quad, vector]
  abel

private theorem axial_even (h : IsAdmissible K) (A B C U V W : Tensor)
    (he : axial K (A + -U) (B + -V) (C + -W) = axial K (A + U) (B + V) (C + W)) :
    axial K (A + U) (B + V) (C + W) =
      axial K A B C + axial K A V W + axial K B W U + axial K C U V := by
  rw [axial_swap₁₃ h U W B, axial_swap₂₃ h U B W, axial_swap₁₂ h U C V, axial_swap₂₃ h U V C]
  simp only [axial_add₁, axial_add₂ h, axial_add₃ h, axial_neg₁, axial_neg₂ h, axial_neg₃ h] at he ⊢
  linarith only [he]

private theorem half_action (A : Polar) :
    transform (turn (-1) 0) (A.even + A.vector) = A.even + -A.vector := by
  have hc : (-1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  norm_num [Polar.even, Polar.vector, Polar.scalar, Polar.quad, transform_add, transform_smul,
    turn_longitudinal hc, turn_transverse, turn_shear, turn_tiltX, turn_tiltY]
  abel

private theorem quarter_action (A : Polar) :
    transform (turn 0 1) (A.scalar + A.quad) = A.scalar + -A.quad := by
  have hc : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  norm_num [Polar.scalar, Polar.quad, transform_add, transform_smul,
    turn_longitudinal hc, turn_transverse, turn_shear]
  abel

theorem vector_parity (h : IsAdmissible K) (A B C : Polar) :
    axial K A.tensor B.tensor C.tensor =
      axial K A.even B.even C.even + axial K A.even B.vector C.vector +
        axial K B.even C.vector A.vector + axial K C.even A.vector B.vector := by
  rw [A.split, B.split, C.split]
  apply axial_even h
  have he := axial_turn h (by norm_num : (-1 : ℝ) ^ 2 + 0 ^ 2 = 1)
    (A.even + A.vector) (B.even + B.vector) (C.even + C.vector)
  rw [half_action, half_action, half_action] at he
  exact he

theorem quad_parity (h : IsAdmissible K) (A B C : Polar) :
    axial K A.even B.even C.even =
      axial K A.scalar B.scalar C.scalar + axial K A.scalar B.quad C.quad +
        axial K B.scalar C.quad A.quad + axial K C.scalar A.quad B.quad := by
  unfold Polar.even
  apply axial_even h
  have he := axial_turn h (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 = 1)
    (A.scalar + A.quad) (B.scalar + B.quad) (C.scalar + C.quad)
  rw [quarter_action, quarter_action, quarter_action] at he
  exact he

end StressTensor.IsingIII.TTT
end
