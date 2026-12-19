module

public import StressTensor.IsingIII.TTT.Wick.Transport.Basic
public import StressTensor.IsingIII.TTT.Wick.Endpoint

/-! The scalar stress uses a two-jet on each half-edge. The frame
records the inverse length scale and the gradient of the scalar weight.
Only a multiple of the identity in the Hessian is a pure trace. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open UniqueCFT

abbrev Port := Unit ⊕ Index ⊕ (Index × Index)

def base : Port := .inl ()
def first (i : Index) : Port := .inr (.inl i)
def second (i j : Index) : Port := .inr (.inr (i, j))

def word : Port → List Index
  | .inl _ => []
  | .inr (.inl i) => [i]
  | .inr (.inr (i,j)) => [i,j]

abbrev Data := Port → ℝ

def grad (f : Data) : Point 2 := fun i => f (first i)
def hess (f : Data) : Tensor := Matrix.of fun i j => f (second i j)
def atPoint (f : Point 2 → ℝ) (x : Point 2) : Data := fun i => differentiate (word i) f x

structure Frame where
  Q : Tensor
  scale : ℝ
  w : Point 2

def affine (Q : Tensor) (r : ℝ) : Frame := ⟨Q, r⁻¹, 0⟩
def kelvin (x : Point 2) : Frame := ⟨inversionMatrix x, radius x ^ 2, -x⟩

def direction (D : Frame) (f : Data) : Point 2 := D.Q.mulVec (grad f)

def correction (D : Frame) (f : Data) : ℝ :=
  -2 * D.scale * (D.w ⬝ᵥ direction D f) - (D.w ⬝ᵥ D.w) * f base

def act (D : Frame) (f : Data) : Data
  | .inl _ => f base
  | .inr (.inl i) => D.scale * direction D f i + D.w i * f base
  | .inr (.inr (i,j)) =>
      D.scale ^ 2 * transform D.Q (hess f) i j +
      3 * D.scale * (D.w i * direction D f j + D.w j * direction D f i) +
      3 * D.w i * D.w j * f base + (1 : Tensor) i j * correction D f

def line (x y : Point 2) (i j : Port) : ℝ := edge scalarProp x y (word i) (word j)

def pull (D E : Frame) (L : Port → Port → ℝ) (i j : Port) : ℝ :=
  act D (fun a => act E (L a) j) i

def vertex (A : Tensor) (f : Port → Port → ℝ) : ℝ :=
  ∑ i, ∑ j, project A i j * (3 / 4 * f (first i) (first j) -
    (f (second i j) base + f base (second i j)) / 8)

def bilinear (A : Tensor) (f g : Data) : ℝ :=
  vertex A (fun i j => f i * g j)

theorem vertex_word (A : Tensor) (f : List Index → List Index → ℝ) :
    scalarVertex A f = vertex A (fun i j => f (word i) (word j)) := rfl

end StressTensor.IsingIII.TTT.Wick.Scalar
end
