module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Definition
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Physical surface readings of a mixed conformal charge in three dimensions.
Directions use the Euclidean unit sphere and its unnormalized area measure. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {k m : ℕ}

abbrev Direction := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Euclidean surface area on the unit sphere, of total mass 4π. -/
def area : Measure Direction := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- The outward unit normal in the coordinate space of the insertions. -/
def normal (w : Direction) : Point 2 := WithLp.ofLp w.val

def point (o : Point 2) (r : ℝ) (w : Direction) : Point 2 := o + r • normal w

/-- Symmetric polarization pairing the velocity with a given normal. -/
def traction (g : Generator) (u n : Point 2) : Tensor :=
  Matrix.of fun i j =>
    (ConformalCharge.velocity g u i * n j + ConformalCharge.velocity g u j * n i) / 2

/-- One additional stress read in the normal direction. -/
def flux (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (g : Generator) (u n : Point 2) : ℝ :=
  K (k + 1) m (Fin.cons u x) y (Fin.cons (traction g u n) A)

/-- Outward flux density at a point of a sphere. The area factor r²
is applied to the integral over directions. -/
def sphereFlux (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (g : Generator) (o : Point 2) (r : ℝ) (w : Direction) : ℝ :=
  flux K x y A g (point o r w) (normal w)

/-- The joint directional derivative, scaling weights and frame rotations
at the insertions selected by the scalar function a. -/
def enclosed (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (a : Point 2 → ℝ) : ℝ :=
  fderiv ℝ (fun z : Config 2 k × Config 2 m => K k m z.1 z.2 A) (x, y)
    (fun i => a (x i) • ConformalCharge.velocity g (x i),
     fun j => a (y j) • ConformalCharge.velocity g (y j)) +
    (3 * (∑ i, a (x i) * dilation g (x i)) + Δ * (∑ j, a (y j) * dilation g (y j))) *
      K k m x y A +
    ∑ i, a (x i) * K k m x y (Function.update A i
      (rotation g (x i) * A i - A i * rotation g (x i)))

/-- Indicator of the open physical ball. -/
def inside (o : Point 2) (r : ℝ) (u : Point 2) : ℝ :=
  if radius (u - o) < r then 1 else 0

end StressTensor.IsingIII.WardCharge.Surface
end
