module

public import StressTensor.IsingIII.TTT.Wick.Transport.Basic
public import StressTensor.IsingIII.TTT.Wick.Spin.Definition

/-! Spinor values and first derivatives form a four-entry vector of
two-component matrices. The transpose in this block space exchanges the
derivative labels only. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open UniqueCFT Filter
open scoped Topology

abbrev Port := Option Index
abbrev Blocks := Matrix Port Port SpinMatrix

def word : Port → List Index
  | none => []
  | some i => [i]

def line (x y : Point 2) : Blocks :=
  Matrix.of fun a b => spinEdge x y (word a) (word b)

def column (A : Tensor) (j : Index) : SpinMatrix :=
  ∑ i, ((project A i j / 2 : ℝ) : ℂ) • pauli i

/-- Rows are incoming legs and columns are outgoing legs. -/
def vertex (A : Tensor) : Blocks := Matrix.of fun a b => match a, b with
  | none, some j => column A j
  | some j, none => -column A j
  | _, _ => 0

def readTrace (M : Blocks) : ℝ := M.trace.trace.re

structure Frame where
  Q : Tensor
  scale : ℝ
  U : SpinMatrix
  dU : Index → SpinMatrix

def matrix (D : Frame) : Blocks := Matrix.of fun a b => match a, b with
  | none, none => D.U
  | some i, none => D.dU i
  | some i, some j => ((D.scale * D.Q i j : ℝ) : ℂ) • D.U
  | none, some _ => 0

def τ (n : Point 2) : ℝ := if n = 0 then 1 else -(radius n ^ 2)

def affine (n : Point 2) (r : ℝ) : Frame :=
  ⟨inversionMatrix n, r⁻¹, if n = 0 then 1 else gamma n, fun _ => 0⟩

def kelvin (x : Point 2) : Frame :=
  ⟨inversionMatrix x, radius x ^ 2, (radius x : ℂ) • gamma x,
    fun i => ((radius x ^ 3 : ℝ) : ℂ) • pauli i -
      ((3 * x i * radius x : ℝ) : ℂ) • gamma x⟩

def Regular (D : Frame) (a : ℝ) : Prop :=
  D.Q.transpose * D.Q = 1 ∧
  (∀ i, D.U * pauli i * D.U = (a : ℂ) • gamma (D.Q.transpose.mulVec (Pi.single i 1))) ∧
  (∃ (c : ℂ) (b : Index → ℂ), ∀ i, D.dU i = c • pauli i + b i • D.U)

def Slope (F : ℝ → SpinMatrix) (D : SpinMatrix) : Prop :=
  ∀ a b, HasDerivAt (fun t => F t a b) (D a b) 0

def PathAt (φ : Point 2 → Point 2) (D : Point 2 → Frame) (x : Point 2) : Prop :=
  ∀ i : Index, ∃ a : ℝ → Point 2, a 0 = x ∧
    (∀ᶠ t in 𝓝 0, φ (a t) = φ x + t • (Pi.single i 1 : Point 2)) ∧
    HasDerivAt a ((D x).scale • (D x).Q.transpose.mulVec (Pi.single i 1)) 0 ∧
    Slope (fun t => (D (a t)).U) ((D x).dU i)

def pull (D E : Frame) (L : Blocks) : Blocks := matrix D * L * (matrix E).transpose

def BaseLaw (φ : Point 2 → Point 2) (D : Point 2 → Frame) (c : ℝ) (x y : Point 2) : Prop :=
  line (φ x) (φ y) none none = (c : ℂ) • ((D x).U * line x y none none * (D y).U)

end StressTensor.IsingIII.TTT.Wick.Spin
end
