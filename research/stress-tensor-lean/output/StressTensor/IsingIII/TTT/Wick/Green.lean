module

public import StressTensor.IsingIII.TTT.Basis

/-! The Green function with the common factor 1/(4π) removed.
All spatial derivatives use the three physical coordinate directions.
On the axial edges of lengths one and two the first four jets have
denominators dividing 32. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

abbrev Index := Fin 3

abbrev Word := List Index

/-- Scalar propagator in units of the inverse sphere area. -/
def green (x : Point 2) : ℝ := (radius x)⁻¹

def diff (i : Index) (f : Point 2 → ℝ) (x : Point 2) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Derivative indices in outermost-first order. -/
def jet : Word → Point 2 → ℝ
  | [] => green
  | i :: is => diff i (jet is)

/-- The two diagonal tests are stored at twice their physical values. -/
abbrev Diag := Index → ℤ

def nTest : Diag := ![-1, -1, 2]

def wTest : Diag := ![2, -2, 0]

def test (a : Diag) : Tensor := diagonal (fun i => (a i : ℝ) / 2)

theorem test_n : test nTest = longitudinal := by
  unfold test longitudinal
  congr 1
  funext i
  fin_cases i <;> norm_num [nTest]

theorem test_w : test wTest = transverse := by
  unfold test transverse
  congr 1
  funext i
  fin_cases i <;> norm_num [wTest]

def kr (i j : Index) : ℤ := if i = j then 1 else 0

def normal (s : ℤ) (i : Index) : ℤ :=
  if i = 2 then (if s < 0 then -1 else 1) else 0

/-- Angular factors for the scalar derivatives of orders zero to four. -/
def unitJet (s : ℤ) : Word → ℤ
  | [] => 1
  | [i] => -normal s i
  | [i,j] => 3 * normal s i * normal s j - kr i j
  | [i,j,k] =>
      -15 * normal s i * normal s j * normal s k +
        3 * (kr i j * normal s k + kr i k * normal s j + kr j k * normal s i)
  | [i,j,k,l] =>
      105 * normal s i * normal s j * normal s k * normal s l -
      15 * (kr i j * normal s k * normal s l + kr i k * normal s j * normal s l +
        kr i l * normal s j * normal s k + kr j k * normal s i * normal s l +
        kr j l * normal s i * normal s k + kr k l * normal s i * normal s j) +
      3 * (kr i j * kr k l + kr i k * kr j l + kr i l * kr j k)
  | _ => 0

/-- The integer representing 32 times a scalar derivative. Only
nonzero signed steps of absolute value 1 or 2 occur in the Wick sums. -/
def edgeJet (s : ℤ) (is : Word) : ℤ :=
  (if s.natAbs = 1 then 32 else 2 ^ (4 - is.length)) * unitJet s is

def IsStep (s : ℤ) : Prop := s = -2 ∨ s = -1 ∨ s = 1 ∨ s = 2

end StressTensor.IsingIII.TTT.Wick
end
