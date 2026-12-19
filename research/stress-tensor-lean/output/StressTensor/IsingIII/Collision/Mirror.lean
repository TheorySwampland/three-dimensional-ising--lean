module

public import StressTensor.IsingIII.Collision.Basic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition

/-! Two magnetic points approach one another at fixed midpoint. Reflect
the half-displacement in the third coordinate, keeping the complex null
direction fixed. This cancels the isotropic terms before differentiation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff Topology

/-- In order, the midpoint, half-displacement and two exterior points. -/
abbrev Space := Config 2 4

def null : Fin 3 → ℂ := ![1, Complex.I, 0]

def reflect (u : Point 2) : Point 2 := ![u 0, u 1, -u 2]

def region : Set Space :=
  {x | x 1 ≠ 0 ∧ x 0 ≠ x 2 ∧ x 0 ≠ x 3 ∧ x 2 ≠ x 3}

def base : Space := ![0, ![1, 0, 1], ![0, 0, 1], ![0, 0, 2]]

/-- The reflected and unreflected approaches to the collision. -/
def place (b : Bool) (t : ℝ) (x : Space) : Space :=
  let u := if b then reflect (x 1) else x 1
  ![x 0 + t • u, x 0 - t • u, x 2, x 3]

def contrast (K : CorrelationKernel) (Δ t : ℝ) (x : Space) : ℝ :=
  (2 * t) ^ (2 * Δ) / (2 * t) ^ 3 *
    (K 4 (place false t x) - K 4 (place true t x))

/-- The three-point stress response, retaining the unnormalized displacement. -/
def angular (p u y w : Point 2) : ℝ :=
  contract (Matrix.vecMulVec u u - Matrix.vecMulVec (reflect u) (reflect u))
    (threePointTensor p y w)

def profile (Δ C : ℝ) (x : Space) : ℝ :=
  (-(3 * Δ) / (8 * Real.pi * C)) * (-(3 * Δ) / (8 * Real.pi)) *
    (radius (x 2 - x 3) ^ (3 - 2 * Δ) / (radius (x 0 - x 2) ^ 3 * radius (x 0 - x 3) ^ 3)) *
    radius (x 1) ^ (1 - 2 * Δ) * angular (x 0) (x 1) (x 2) (x 3)

/-- Coordinate direction i in the j-th three-dimensional block. -/
def axis (j : Fin 4) (i : Fin 3) : Space := Pi.single j (Pi.single i 1)

theorem null_sq : (∑ i, null i * null i) = 0 := by
  simp [Fin.sum_univ_three, null, Complex.I_mul_I]

theorem base_mem : base ∈ region := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have he := congrFun h 0
    norm_num [base] at he
  · have he := congrFun h 2
    norm_num [base] at he
  · have he := congrFun h 2
    norm_num [base] at he
  · have he := congrFun h 2
    norm_num [base] at he

end StressTensor.IsingIII.Collision
end
