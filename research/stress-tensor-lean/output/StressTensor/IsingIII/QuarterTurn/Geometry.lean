module

public import StressTensor.IsingIII.QuarterTurn.Basic
import Mathlib.Tactic.Ring

/-! Complex rapidity and Euclidean rotation in the first two coordinates. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open QFTInfra.WickRotationReconstruction (wickRotate)

/-- A quarter turn takes the first spatial coordinate to Euclidean time. -/
def turn (x : Point 2) : Point 2 := ![x 1, -x 0, x 2]

def rotate (α : ℝ) (x : Point 2) : Point 2 :=
  ![x 0 * Real.cos α + x 1 * Real.sin α, x 1 * Real.cos α - x 0 * Real.sin α, x 2]

def boost (z : ℂ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![Complex.cosh z * p 0 + Complex.sinh z * p 1,
    Complex.sinh z * p 0 + Complex.cosh z * p 1, p 2]

def boosted {n : ℕ} (X : Config 2 n) (z : ℂ) : Fin n → Fin 3 → ℂ :=
  fun i => boost z (wickRotate X i)

theorem rotate_quarter : rotate (Real.pi / 2) = turn := by
  funext x
  simp [rotate, turn]

variable {n : ℕ} (X : Config 2 n)

/-- Imaginary rapidity agrees with Wick rotation after Euclidean rotation. -/
theorem boosted_vertical (α : ℝ) :
    boosted X ((α : ℂ) * Complex.I) = wickRotate (rotate α ∘ X) := by
  funext i j
  fin_cases j <;> simp [boosted, boost, wickRotate, rotate,
    Complex.cosh_mul_I, Complex.sinh_mul_I]
  · ring
  · rw [mul_assoc (Complex.sin _) Complex.I, ← mul_assoc Complex.I Complex.I,
      Complex.I_mul_I]
    ring

theorem boosted_entire : Differentiable ℂ (boosted X) := by
  refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => ?_
  fin_cases j <;> simp [boosted, boost]

end StressTensor.IsingIII.QuarterTurn
end
