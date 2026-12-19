module

public import StressTensor.IsingIII.TTT.Wick.Green

/-! Actual coordinate derivatives of a propagator with independent
departure and arrival variables. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

/-- A word of coordinate derivatives, with the first index outermost. -/
def wordDiff : Word → (Point 2 → ℝ) → Point 2 → ℝ
  | [], f => f
  | i :: w, f => diff i (wordDiff w f)

/-- Keep the endpoints independent until both words have been applied. -/
def endpoint (l r : Word) (F : Point 2 → Point 2 → ℝ) (x y : Point 2) : ℝ :=
  wordDiff l (fun z => wordDiff r (F z) y) x

/-- Normalized scalar propagator with initial displacement derivatives w. -/
def propagator (w : Word) (x y : Point 2) : ℝ := jet w (x - y) / (4 * Real.pi)

theorem propagator_scalar (x y : Point 2) :
    propagator [] x y = 1 / (4 * Real.pi * radius (x - y)) := by
  simp only [propagator, jet, green, div_eq_mul_inv, one_mul, mul_inv]
  ring

end StressTensor.IsingIII.TTT.Wick
end
