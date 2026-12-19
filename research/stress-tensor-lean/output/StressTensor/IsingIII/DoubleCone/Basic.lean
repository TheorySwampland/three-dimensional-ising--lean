module

public import StressTensor.TwoPoint.Geometry

/-! The Euclidean ball chart and its real-time double-cone chart.
All rational expressions are used on their indicated open domains. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

def cone : Set (Point 2) := {z | |z 0| + Real.sqrt (z 1 ^ 2 + z 2 ^ 2) < 1}
def wedge : Set (Point 2) := {z | |z 0| < z 1}

def euclideanDenom (z : Point 2) : ℝ := 1 - 2 * z 1 + radius z ^ 2
def euclideanScale (z : Point 2) : ℝ := 2 / euclideanDenom z

def h (z : Point 2) : Point 2 :=
  ![2 * z 0 / euclideanDenom z, (1 - radius z ^ 2) / euclideanDenom z,
    2 * z 2 / euclideanDenom z]

def k (z : Point 2) : Point 2 := ![h z 1, -h z 0, h z 2]

theorem k_apply (z : Point 2) :
    k z = ![(1 - radius z ^ 2) / euclideanDenom z, -(2 * z 0) / euclideanDenom z,
      2 * z 2 / euclideanDenom z] := by
  rw [neg_div]
  rfl

def rho (z : Point 2) : Point 2 := ![z 0, -z 1, z 2]
def theta (z : Point 2) : Point 2 := ![-z 0, z 1, z 2]

def d (z : Point 2) : ℝ := (1 - z 1) ^ 2 + z 2 ^ 2 - z 0 ^ 2
def dInv (z : Point 2) : ℝ := (1 + z 1) ^ 2 + z 2 ^ 2 - z 0 ^ 2

def g (z : Point 2) : Point 2 :=
  ![2 * z 0 / d z, (1 + z 0 ^ 2 - z 1 ^ 2 - z 2 ^ 2) / d z, 2 * z 2 / d z]

def gInv (z : Point 2) : Point 2 :=
  ![2 * z 0 / dInv z, (z 1 ^ 2 + z 2 ^ 2 - z 0 ^ 2 - 1) / dInv z, 2 * z 2 / dInv z]

def scale (z : Point 2) : ℝ := 2 / d z
def invScale (z : Point 2) : ℝ := 2 / dInv z

/-- Spatial reflection after a Lorentzian inversion about the first
spatial unit vector. Index zero is time. -/
def L (z : Point 2) : Tensor :=
  let u : Point 2 := ![z 0, z 1 - 1, z 2]
  Matrix.of fun i j => (if i = 1 then -1 else 1) *
    ((if i = j then 1 else 0) - 2 * u i * (if j = 0 then -u j else u j) / d z)

/-- Reflections on the two sides of the forward differential give the
normalized inverse differential. -/
def LInv (z : Point 2) : Tensor :=
  Matrix.of fun i j => (if i = 1 then -1 else 1) * L (rho z) i j * (if j = 1 then -1 else 1)

end StressTensor.IsingIII.DoubleCone
end
