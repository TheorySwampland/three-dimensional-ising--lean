module

public import StressTensor.IsingIII.WardCharge.Surface.Geometry

/-! Smooth and spherical readings of a complex Euclidean current in three
dimensions. The physical surface area is not normalized to probability. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

/-- The coordinates are real and the current components can be complex. -/
abbrev Current := Point 2 → Fin 3 → ℂ

def divField (J : Current) (u : Point 2) : ℂ :=
  ∑ i : Fin 3, fderiv ℝ (fun v => J v i) u (Pi.single i 1)

/-- Regularity and conservation are required only away from the insertions. -/
def regular (P : Set (Point 2)) (J : Current) : Prop :=
  ∀ u ∉ P, ContDiffAt ℝ 1 J u ∧ divField J u = 0

def density (J : Current) (χ : RealTest) (u : Point 2) : ℂ :=
  ∑ i, (partialTest i χ u : ℂ) * J u i

def charge (J : Current) (χ : RealTest) : ℂ := ∫ u, density J χ u

def flux (J : Current) (u n : Point 2) : ℂ :=
  ∑ i, (n i : ℂ) * J u i

def sphereFlux (J : Current) (o : Point 2) (r : ℝ) (w : Surface.Direction) : ℂ :=
  flux J (Surface.point o r w) (Surface.normal w)

/-- The charge uses the negative outward flux on the physical sphere. -/
def sphereCharge (J : Current) (o : Point 2) (r : ℝ) : ℂ :=
  -(r ^ 2 : ℝ) • ∫ w, sphereFlux J o r w ∂Surface.area

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
