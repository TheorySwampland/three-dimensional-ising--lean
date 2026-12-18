module

public import StressTensor.Route.Geometry.Energy

/-! The finite four-color graph in either chamber, with the original
positive orientation labels, free boundary, and coupling. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxBond)

namespace Geometry

def foldEdges {f : Fold} (hf : Covers f) (hc : Cubic f) (R : ℕ) : Edges f R where
  u := left hf
  v := right hf
  left := valid_left hf
  right := valid_right hf
  adjacent := retained hf
  degree := degree hf R
  weight_eq := weight_folding hf hc

end Geometry

/-- Fold across x₀ = x₁ and x₀ = −x₁ into the chamber x₀ ≥ |x₁|. -/
def diagonalEdges (R : ℕ) : Edges diagonal R :=
  Geometry.foldEdges Geometry.diagonal_covers Geometry.diagonal_cubic R

/-- Fold across x₀ = 0 and x₁ = 0 into the closed positive quadrant. -/
def coordinateEdges (R : ℕ) : Edges coordinate R :=
  Geometry.foldEdges Geometry.coordinate_covers Geometry.coordinate_cubic R

theorem diagonal_no_loop (R : ℕ) (e : BoxBond) :
    (diagonalEdges R).u e ≠ (diagonalEdges R).v e :=
  Geometry.no_loop Geometry.diagonal_covers e

theorem coordinate_no_loop (R : ℕ) (e : BoxBond) :
    (coordinateEdges R).u e ≠ (coordinateEdges R).v e :=
  Geometry.no_loop Geometry.coordinate_covers e

end StressTensor.Route
end
