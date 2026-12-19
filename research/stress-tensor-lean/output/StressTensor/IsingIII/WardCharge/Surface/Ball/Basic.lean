module

public import StressTensor.IsingIII.WardCharge.Surface.Geometry
public import StressTensor.IsingIII.WardCharge.Surface.Region

/-! The geometric region data for a physical ball. The surface measure
is the pushforward of the angular area multiplied by the square radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface.Ball

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

def interiorSet (o : Point 2) (r : ℝ) : Set (Point 2) := {u | radius (u - o) < r}

def boundaryMeasure (o : Point 2) (r : ℝ) : Measure (Point 2) :=
  ENNReal.ofReal (r ^ 2) • Measure.map (point o r) area

def outward (o : Point 2) (r : ℝ) (u : Point 2) : Point 2 := r⁻¹ • (u - o)

end StressTensor.IsingIII.WardCharge.Surface.Ball
end
