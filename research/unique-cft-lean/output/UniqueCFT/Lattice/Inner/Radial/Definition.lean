module

public import UniqueCFT.Lattice.Inner.Polygon.Physical
public import UniqueCFT.Entropy.Inner.Polygon.Label

/-! Radial lower bound at fixed polygon label in logarithmic coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Set Real QFTModel.Ising3D
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon

/-- The main term retains the full turning angle of the polygon.
The two losses come from finite arms and the angular cutoff. -/
def RadialLower (ν : CriticalState) (p K : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ q : ℝ, 0 < q →
  ∀ᵐ s ∂volume.restrict (Iio (Real.log q)),
    Real.pi * straightLog (planeEntropy ν) s -
      K * residual ν (fun _ => 1) (side n q (Real.exp s) / Real.exp s) s -
      K * (n:ℝ)^p * cutSlope ν (baseMask p) s ≤
    deriv (fun x => polygonCost (planeEntropy ν) n q (Real.exp x)) s

end UniqueCFT.Selection.FiniteArm
end
