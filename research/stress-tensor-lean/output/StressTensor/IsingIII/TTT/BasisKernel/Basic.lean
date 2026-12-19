module

public import StressTensor.IsingIII.TTT.Reconstruction

/-! Frame-free realization of the two axial amplitudes. For a reflection
R the longitudinal projector is (1-R)/2. The vector part is recorded as
the rank-one matrix u nᵀ, so the sign of n never has to be chosen. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

def proj (R : Tensor) : Tensor := (1 / 2 : ℝ) • (1 - R)

def plane (R : Tensor) : Tensor := 1 - proj R

def st (A : Tensor) : Tensor := (polar A).tensor

def scalar (R A : Tensor) : ℝ := contract (proj R) (st A)

def vector (R A : Tensor) : Tensor := plane R * st A * proj R

def block (R A : Tensor) : Tensor :=
  plane R * st A * plane R + (scalar R A / 2) • plane R

def vectorPair (R B C : Tensor) : ℝ := contract (vector R B) (vector R C)

def blockPair (R B C : Tensor) : ℝ := contract (block R B) (block R C)

def mixed (R A B C : Tensor) : ℝ :=
  (contract (vector R B) (block R A * vector R C) +
    contract (vector R C) (block R A * vector R B)) / 2

/-- The polynomial evaluated at longitudinal reflection R. -/
def shape (p q : ℝ) (R A B C : Tensor) : ℝ :=
  p * scalar R A * scalar R B * scalar R C +
    (-4 * q) * (scalar R A * vectorPair R B C + scalar R B * vectorPair R C A +
      scalar R C * vectorPair R A B) +
    (q / 2) * (scalar R A * blockPair R B C + scalar R B * blockPair R C A +
      scalar R C * blockPair R A B) +
    (4 * (p - 3 * (q / 2)) / 9) * (mixed R A B C + mixed R B C A + mixed R C A B)

/-- The ordered edge reflections give the longitudinal reflection in
the chart centered at y. -/
def loop (u x y : Point 2) : Tensor :=
  inversionMatrix (x - y) * inversionMatrix (x - u) * inversionMatrix (u - y)

def value (p q : ℝ) (u x y : Point 2) (A B C : Tensor) : ℝ :=
  shape p q (loop u x y) (transform (inversionMatrix (u - y)) A)
    (transform (inversionMatrix (x - y)) B) (transform (loop u x y) C) / weight u x y

/-- The homogeneous kernel with one spectator at infinity. -/
def profile (p q : ℝ) (A C : Tensor) (z : Point 2) (B : Tensor) : ℝ :=
  shape p q (inversionMatrix z) A B (transform (inversionMatrix z) C) / radius z ^ 3

end StressTensor.IsingIII.TTT.BasisKernel
end
