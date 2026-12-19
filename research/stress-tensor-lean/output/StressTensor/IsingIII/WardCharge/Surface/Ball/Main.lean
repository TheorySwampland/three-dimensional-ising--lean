module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface.Region.Definition
public import StressTensor.IsingIII.WardCharge.Surface.Ball.Boundary
import StressTensor.IsingIII.WardCharge.Surface.Ball.Gauss

/-! The physical ball realizes the geometric Gauss–Green interface.
Its normal trace and selector coincide with those of the direct sphere law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface.Ball

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {r : ℝ} {k m : ℕ}

/-- Ordinary ball data satisfy the full geometric hypothesis, independently
of any field, insertion or calibration. -/
theorem isGaussRegion (o : Point 2) (hr : 0 < r) :
    ConformalCharge.Surface.Region.IsGaussRegion
      (interiorSet o r) (boundaryMeasure o r) (outward o r) := by
  have h := region_of_gauss o hr (gauss o hr)
  exact ⟨h.isOpen,h.compact,h.finite,h.boundary,h.measurable,h.unit,h.gauss⟩

theorem indicator_eq (o : Point 2) (r : ℝ) :
    (interiorSet o r).indicator (fun _ => (1 : ℝ)) = ConformalCharge.Surface.inside o r := by
  funext u
  by_cases h : radius (u-o) < r
  · exact (Set.indicator_of_mem (show u ∈ interiorSet o r from h) _).trans (ite_eq_left h).symm
  exact (Set.indicator_of_notMem (show u ∉ interiorSet o r from h) _).trans (ite_eq_right h).symm

/-- Equality of the two surface readings, including their normalizations. -/
theorem flux_eq (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (g : Generator) (o : Point 2) (hr : 0 < r) :
    (∫ u, ConformalCharge.Surface.flux K x y A g u (outward o r u) ∂boundaryMeasure o r) =
      r ^ 2 * ∫ w, ConformalCharge.Surface.sphereFlux K x y A g o r w
        ∂ConformalCharge.Surface.area := by
  rw [boundary_change o hr]
  simp only [outward_point o hr]
  rfl

end StressTensor.IsingIII.WardCharge.Surface.Ball
end
