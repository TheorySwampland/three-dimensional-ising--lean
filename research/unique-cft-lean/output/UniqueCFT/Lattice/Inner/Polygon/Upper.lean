module

public import UniqueCFT.Lattice.Inner.Radial.Definition

/-! The upper radial comparison at a fixed inradius. The main term
has the exact coefficient π at each polygon order. A single measurable
error may serve all inradii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D

open UniqueCFT.Entropy.Sweep.Inner.Polygon

/-- Radial derivative bound with an integrable error independent of q. -/
def RadialUpper (ν : CriticalState) (α p K : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ G : ℝ → ℝ, Measurable G ∧ (∀ s, 0 ≤ G s) ∧
    (∀ t, Weighted α G t ∧ smooth α G t ≤
      K * (1 + armReading ν α 1 t + (n:ℝ)^p * baseReading ν α p t)) ∧
    ∀ q : ℝ, 0 < q → ∀ᵐ s ∂volume.restrict (Iio (log q)),
      deriv (fun x => polygonCost (planeEntropy ν) n q (exp x)) s ≤
        π * straightLog (planeEntropy ν) s + G s


end UniqueCFT.Selection.FiniteArm
end
