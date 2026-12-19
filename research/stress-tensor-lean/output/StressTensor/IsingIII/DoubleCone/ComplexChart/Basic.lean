module

public import StressTensor.IsingIII.DoubleCone.ComplexChart.Frame
public import StressTensor.IsingIII.RealTime.Tube.Geometry

/-! The rational double-cone chart in complex spacetime. On the real
slice all four expressions restrict to the Lorentzian chart, including
at the level of the normalized differential. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.ComplexChart

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime.Tube

abbrev TensorC := Matrix (Fin 3) (Fin 3) ℂ

def realMatrix (A : Tensor) : TensorC := Matrix.of fun i j => (A i j : ℂ)

def dC (z : PointC) : ℂ := (1 - z 1) ^ 2 + z 2 ^ 2 - z 0 ^ 2

def scaleC (z : PointC) : ℂ := 2 / dC z

def gC (z : PointC) : PointC :=
  ![2 * z 0 / dC z, (1 + z 0 ^ 2 - z 1 ^ 2 - z 2 ^ 2) / dC z, 2 * z 2 / dC z]

def LC (z : PointC) : TensorC :=
  let u : PointC := ![z 0, z 1 - 1, z 2]
  Matrix.of fun i j => (if i = 1 then -1 else 1) *
    ((if i = j then 1 else 0) - 2 * u i * (if j = 0 then -u j else u j) / dC z)

/-- The scalar test acquires the conformal weight with volume subtracted. -/
def factorC (Δ : ℝ) (z : PointC) : ℂ := scaleC z ^ ((Δ : ℂ) - 3)

def wickFrame : TensorC := diagonal ![Complex.I, 1, 1]
def wickFrameInv : TensorC := diagonal ![-Complex.I, 1, 1]

def wick (z : Point 2) : PointC := ![Complex.I * (z 0 : ℂ), (z 1 : ℂ), (z 2 : ℂ)]

theorem dC_real (x : Point 2) : dC (realPoint x) = (d x : ℂ) := by
  simp [dC, realPoint, d]

theorem scaleC_real (x : Point 2) : scaleC (realPoint x) = (scale x : ℂ) := by
  simp [scaleC, dC_real, scale]

theorem gC_real (x : Point 2) : gC (realPoint x) = realPoint (g x) := by
  funext i
  rw [gC, dC_real]
  fin_cases i <;> norm_num [realPoint, g]

theorem LC_real (x : Point 2) : LC (realPoint x) = realMatrix (L x) := by
  ext i j : 1
  simp only [LC, realMatrix, L, Matrix.of_apply, dC_real]
  fin_cases i <;> fin_cases j <;> norm_num [realPoint]

theorem wickFrame_cancel : wickFrame * wickFrameInv = 1 := by
  rw [wickFrame, wickFrameInv, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem wickFrameInv_cancel : wickFrameInv * wickFrame = 1 := by
  rw [wickFrame, wickFrameInv, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

end StressTensor.IsingIII.DoubleCone.ComplexChart
end
