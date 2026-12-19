module

public import StressTensor.IsingIII.TTT.Basic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Definition

/-! The reference axis and polarization basis in the normalization of the
three-stress kernel. The first two readings use only the two specified
diagonal tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

def pole : Point 2 := Pi.single 2 1

theorem pole_ne : pole ≠ 0 := by
  intro h
  have := congrFun h 2
  norm_num [pole] at this

theorem pole_radius : radius pole = 1 := by
  norm_num [radius, pole, Fin.sum_univ_three, Pi.single_apply]

theorem pole_reflection : inversionMatrix pole = diagonal ![1, 1, -1] := by
  rw [inversionMatrix, pole_radius]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pole, Pi.single_apply, vecMulVec_apply, Matrix.one_apply, diagonal_apply]

theorem polar_flip (A : Tensor) : polar (transform (inversionMatrix pole) A) = (polar A).flip := by
  rw [pole_reflection]
  simp only [polar, Polar.flip]
  congr 1 <;> norm_num [transform, diagonal_mul, mul_diagonal,
    Matrix.trace, Fin.sum_univ_three] <;> ring

def tiltX : Tensor := !![0,0,1; 0,0,0; 1,0,0]

def tiltY : Tensor := !![0,0,0; 0,0,1; 0,1,0]

def shear : Tensor := !![0,1,0; 1,0,0; 0,0,0]

theorem Polar.expand (A : Polar) :
    A.tensor = A.a • longitudinal + A.x • tiltX + A.y • tiltY +
      A.p • transverse + A.q • shear := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tensor, longitudinal, transverse, shear, tiltX, tiltY, diagonal_apply] <;> ring

def alpha (K : Kernel) : ℝ := axial K longitudinal longitudinal longitudinal

def beta (K : Kernel) : ℝ := axial K longitudinal tiltX tiltX

def gamma (K : Kernel) : ℝ := axial K transverse longitudinal transverse / 2

def delta (K : Kernel) : ℝ := axial K transverse tiltX tiltX

theorem mixed_reading (K : MixedKernel) :
    alpha (ofMixed K) = 8 * (4 * Real.pi) ^ 3 *
        K 3 0 ![-pole, 0, pole] Fin.elim0 ![longitudinal, longitudinal, longitudinal] ∧
    2 * gamma (ofMixed K) = 8 * (4 * Real.pi) ^ 3 *
        K 3 0 ![-pole, 0, pole] Fin.elim0 ![transverse, longitudinal, transverse] := by
  refine ⟨rfl, ?_⟩
  rw [gamma, mul_div_cancel₀ _ two_ne_zero]
  rfl

theorem form_reading (α β γ δ : ℝ) :
    form α β γ δ (polar longitudinal) (polar longitudinal) (polar longitudinal) = α ∧
    form α β γ δ (polar transverse) (polar longitudinal) (polar transverse) = 2 * γ := by
  norm_num [form, polar, Polar.dot, Polar.pair, Polar.sandwich, longitudinal, transverse,
    Matrix.trace, Fin.sum_univ_three, diagonal_apply]
  ring

end StressTensor.IsingIII.TTT
end
