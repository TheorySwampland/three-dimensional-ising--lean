module

public import StressTensor.IsingIII.WardCharge.Surface.Basic

/-! A geometric Gauss–Green interface for bounded open regions.
The divergence identity concerns ordinary compact C¹ vector fields. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

/-- Coordinate divergence in three dimensions. -/
def divField (F : Point 2 → Point 2) (u : Point 2) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun z => F z i) u (Pi.single i 1)

/-- A region with finite boundary measure and its outward unit normal.
The data and the test-field law are independent of the Ising model. -/
structure IsGaussRegion (U : Set (Point 2)) (S : Measure (Point 2))
    (N : Point 2 → Point 2) : Prop where
  isOpen : IsOpen U
  compact : IsCompact (closure U)
  finite : IsFiniteMeasure S
  boundary : ∀ᵐ u ∂S, u ∈ frontier U
  measurable : AEStronglyMeasurable N S
  unit : ∀ᵐ u ∂S, radius (N u) = 1
  gauss : ∀ F : Point 2 → Point 2, ContDiff ℝ 1 F → HasCompactSupport F →
    (∫ u in U, divField F u) = ∫ u, F u ⬝ᵥ N u ∂S

end StressTensor.IsingIII.WardCharge.Surface
end
