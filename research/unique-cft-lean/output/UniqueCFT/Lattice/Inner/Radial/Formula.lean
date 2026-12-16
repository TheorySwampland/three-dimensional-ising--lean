module

public import UniqueCFT.Entropy.Inner.Radial.Weight
public import UniqueCFT.Entropy.Inner.Polygon.Root
public import UniqueCFT.Lattice.Inner.Radial.Definition

/-! The signed radial variation formula for the physical plane entropy.
The loss at each root is measured against the tangent disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Set Real QFTModel.Ising3D
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon

/-- Entropy drop from a single disk to the rounded polygon at the same root. -/
def radialDrop (ν : CriticalState) (n : ℕ) (q t θ : ℝ) :=
  rootMean (planeEntropy ν) (exp t) -
    rootCost (planeEntropy ν) (rounded n (side n q (exp t)) (exp t)) (capPoint (exp t) 0 θ)

/-- Signed first variation at fixed inradius in logarithmic time. -/
def RadialFormula (ν : CriticalState) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ q : ℝ, 0 < q →
  ∀ᵐ t ∂volume.restrict (Iio (Real.log q)),
    deriv (fun x => polygonCost (planeEntropy ν) n q (exp x)) t =
      2 * n * (exp t)^2 *
        (∫ θ in Ioo 0 (turn n), radialWeight n θ * radialDrop ν n q t θ) -
      (sideFactor n - π) * (straightLog (planeEntropy ν) t - pairLog (planeEntropy ν) t)

end UniqueCFT.Selection.FiniteArm
end
