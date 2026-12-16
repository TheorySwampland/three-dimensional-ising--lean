module

public import UniqueCFT.Conformal.Diamond.Geometry

/-! The Lorentzian special conformal variation and its transpose on
compactly supported real tests. The real time generator carries the
factor one half of the Euclidean Ward vector convention. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- The first-order part of the real-time special conformal generator. -/
def realTimeVector (x : Point 2) : Point 2 :=
  x 0 • x - (minkowski x x / 2) • time

/-- The transpose includes the divergence 3t in spacetime dimension three. -/
def realTimeVariation (Δ : ℝ) (f : RealTest) (x : Point 2) : ℝ :=
  -fderiv ℝ f x (realTimeVector x) + (Δ - 3) * x 0 * f x

/-- The real-time Ward identity on products of real compact tests.
The joint test in each summand has exactly one insertion varied. -/
def RealTimeWard (Δ : ℝ) (W : NPointFamily 2) : Prop :=
  ∀ (n : ℕ) (f : Fin n → RealTest), (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) →
    ∀ g : Fin n → RealTest, (∀ i x, g i x = realTimeVariation Δ (f i) x) →
    ∀ h : Fin n → Test 2 n,
      (∀ i x, h i x = ∏ j, ((Function.update f i (g i)) j (x j) : ℂ)) →
        ∑ i, W n (h i) = 0

/-- Time component in the real signature. -/
theorem realTimeVector_zero (x : Point 2) :
    realTimeVector x 0 = ((x 0)^2 + (x 1)^2 + (x 2)^2) / 2 := by
  simp only [realTimeVector, minkowski, Pi.sub_apply, Pi.smul_apply, time_zero, smul_eq_mul]
  ring

/-- Spatial components in the real signature. -/
theorem realTimeVector_succ (x : Point 2) (j : Fin 2) :
    realTimeVector x j.succ = x 0 * x j.succ := by
  fin_cases j <;> simp [realTimeVector, time]

end UniqueCFT.Diamond
end
