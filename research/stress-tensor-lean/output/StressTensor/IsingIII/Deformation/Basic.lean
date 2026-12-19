module

public import StressTensor.IsingIII.Strain.Basic

/-! Local tests for a scalar field move as densities. The weight on
test functions includes the absolute Jacobian of the inverse map. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Deformation

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

structure Change where
  φ : Point 2 ≃ₜ Point 2
  a : Point 2 → ℝ
  smooth : ContDiff ℝ ∞ φ
  inverse : ContDiff ℝ ∞ φ.symm
  amplitude : ContDiff ℝ ∞ a
  positive : ∀ x, 0 < a x

namespace Change

variable (F : Change)

def weight (y : Point 2) : ℝ :=
  F.a (F.φ.symm y) * |(fderiv ℝ F.φ.symm y).det|

/-- The identity defining a local pullback on compact test functions. -/
def Pulls (f g : RealTest) : Prop :=
  ∀ y, g y = F.weight y * f (F.φ.symm y)

/-- Ratio of the transformed and untransformed two-point kernels. -/
def ratio (Δ : ℝ) (x y : Point 2) : ℝ :=
  F.a x * F.a y * (radius (F.φ x - F.φ y) / radius (x - y)) ^ (-2 * Δ)

def Anisotropic (p : Point 2) : Prop :=
  ∃ e f : Point 2, radius e = 1 ∧ radius f = 1 ∧
    radius (fderiv ℝ F.φ p e) ≠ radius (fderiv ℝ F.φ p f)

end Change
end StressTensor.IsingIII.Deformation
end
