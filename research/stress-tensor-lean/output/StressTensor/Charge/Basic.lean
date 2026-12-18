module

public import StressTensor.ThreePoint.Basic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward

/-! Profiles for the Ward measurement. The dilation cutoff has length t.
Magnetic probes have length t², with fixed centers 0 and e. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

def e : Point 2 := ![1, 0, 0]

def shell (χ : ℝ → ℝ) (u : Point 2) : Tensor :=
  (2 * deriv χ (radius u ^ 2)) • Matrix.vecMulVec u u

/-- Magnetic test and its infinitesimal dilation in the scaled coordinates. -/
structure Window (Δ : ℝ) (χ : ℝ → ℝ) (f F : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  inner : ∀ r : ℝ, |r| ≤ 1 → χ r = 1
  outer : ∀ r : ℝ, 4 ≤ |r| → χ r = 0
  compact : HasCompactSupport f
  cont : Continuous f
  mass : (∫ x, f x) = 1
  compactF : HasCompactSupport F
  contF : Continuous F
  massF : (∫ x, F x) = Δ
  tests : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ (a b : RealTest) (v : Fin 3 → RealTest)
      (H : Point 2 → Tensor) (ρ : Point 2 → ℝ),
    IsCompactFamily v ∧ IsTensorTest (strain v) ∧ IsTensorTest H ∧
    (∀ u, strain v u = H u + ρ u • (1 : Tensor)) ∧
    (∀ u, H (t • u) = shell χ u) ∧
    (∀ x, a (t ^ 2 • x) = f x) ∧ (∀ y, b (e + t ^ 2 • y) = f y) ∧
    (∀ x, wardTest Δ v a (t ^ 2 • x) = F x) ∧ wardTest Δ v b = 0

/-- Desingularized three-point profile. Only positive t and the trace at
zero enter the limit. The other side is filled in by the same reflection. -/
def profile (Δ : ℝ) (χ : ℝ → ℝ) (t : ℝ) (u x y : Point 2) : ℝ :=
  if 0 < t then
    let z := t • u
    let a := t ^ 2 • x
    let b := e + t ^ 2 • y
    t ^ 3 * (radius (a - b) ^ (3 - 2 * Δ) / (radius (z - a) ^ 3 * radius (z - b) ^ 3)) *
      contract (shell χ u) (threePointTensor z a b)
  else (2 / 3 : ℝ) * (2 * deriv χ (radius u ^ 2) / radius u)

end StressTensor.Charge
end
