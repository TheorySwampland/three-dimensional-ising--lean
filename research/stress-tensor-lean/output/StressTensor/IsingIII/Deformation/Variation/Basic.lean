module

public import StressTensor.IsingIII.Strain.Basic

/-! A local flow for the inverse motion of a magnetic test. The
parameter is smoothly cut off outside a neighborhood of zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Deformation.Variation

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Strain (velocity)
open scoped Topology ContDiff

/-- The local group law suffices even though the slices are defined at
all times. Stationary points stay fixed under the time cutoff. -/
structure Motion (v : Fin 3 → RealTest) where
  φ : ℝ → (Point 2 ≃ₜ Point 2)
  r : ℝ
  pos : 0 < r
  smooth : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => φ z.1 z.2)
  inverse : ∀ t : ℝ, ContDiff ℝ ∞ (φ t).symm
  zero : ∀ x, φ 0 x = x
  tangent : ∀ x, HasDerivAt (fun t => φ t x) (-velocity v x) 0
  fixed : ∀ t x, velocity v x = 0 → φ t x = x
  add : ∀ t : ℝ, |t| < r → ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, φ (t + s) x = φ t (φ s x)

namespace Motion

variable {v : Fin 3 → RealTest} (B : Motion v)

theorem smooth_time (t : ℝ) : ContDiff ℝ ∞ (B.φ t) :=
  B.smooth.comp (contDiff_const.prodMk contDiff_id)

def jac (t : ℝ) (x : Point 2) : ℝ := |(fderiv ℝ (B.φ t) x).det|

def weight (Δ t : ℝ) (x : Point 2) : ℝ := B.jac t x ^ (1 - Δ / 3)

def evaluate (Δ t : ℝ) (f : RealTest) (x : Point 2) : ℝ :=
  B.weight Δ t x * f (B.φ t x)

end Motion
end StressTensor.IsingIII.Deformation.Variation
end
