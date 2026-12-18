module

public import StressTensor.Affine.Locality.Coupling.Outer
public import StressTensor.Affine.Jensen
public import UniqueCFT.Observation.MixtureFactor

/-! The common experiment keeps the exterior report, an auxiliary
noise vector, and the true interior signal with its own noise. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality.Coupling

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Mixture

abbrev Triple (D : Finset Site) := (Space D × Space D) × Space D

def noise (D : Finset Site) : Measure (Triple D) :=
  (Ward.noise D).prod (stdGaussian (Space D))

instance probability_noise (D : Finset Site) : IsProbabilityMeasure (noise D) := by
  unfold noise Ward.noise
  infer_instance

variable {D : Finset Site}

def joint (a : Site → ℝ) (B : Finset ↥D) (σ : State D) (w : Triple D) : Triple D :=
  ((outerSignal B a σ + w.1.1,w.1.2), Norm.innerSignal D a B σ + w.2)

def priorDensity (ν : CriticalState) (a : Site → ℝ) (B : Finset ↥D) (z : Triple D) : ℝ :=
  conditionalDensity (Norm.outerPrior ν D a B) (Norm.innerSignal D a B) (z.1.1,z.2)

def experiment (ν : CriticalState) (a : Site → ℝ) (B : Finset ↥D) : Measure (Triple D) :=
  densityMeasure ((outer ν a B).prod (stdGaussian (Space D))) (priorDensity ν a B)

end StressTensor.Affine.Locality.Coupling
