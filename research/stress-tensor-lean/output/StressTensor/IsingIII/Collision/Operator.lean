module

public import StressTensor.IsingIII.Collision.Mirror
public import StressTensor.IsingIII.Collision.Even.Derivative

/-! Pullback directions for the two colliding slots and their spectators.
The common factor 2t clears the small scale in the relative derivative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open EvenOrder (jet)
open scoped ContDiff Topology

/-- The two signs distinguish the colliding endpoints. -/
def direction (t : ℝ) (j : Fin 4) (i : Fin 3) : Space :=
  ![t • axis 0 i + axis 1 i, t • axis 0 i - axis 1 i,
    (2 * t) • axis 2 i, (2 * t) • axis 3 i] j

/-- The magnetic charge in the coordinates of the colliding pair. -/
def charge (m : ℕ) (t : ℝ) (f : Space → ℝ) (x : Space) : ℂ :=
  ∑ j : Fin 4, jet m f (direction t j) null x

/-- Replace one relative derivative by a midpoint derivative in each
possible slot. This is half of the first coefficient for odd orders. -/
def leading (m : ℕ) (f : Space → ℝ) (x : Space) : ℂ :=
  ∑ I : Fin m → Fin 3, (∏ i, null (I i)) * ∑ s : Fin m,
    (iteratedFDeriv ℝ m f x
      (Function.update (fun i => axis 1 (I i)) s (axis 0 (I s))) : ℂ)

/-- At order n+1 there is one midpoint derivative and n relative ones. -/
def principal (n : ℕ) (f : Space → ℝ) (x : Space) : ℂ :=
  ∑ i, null i * jet n (fun y => fderiv ℝ f y (axis 0 i)) (axis 1) null x

end StressTensor.IsingIII.Collision
end
