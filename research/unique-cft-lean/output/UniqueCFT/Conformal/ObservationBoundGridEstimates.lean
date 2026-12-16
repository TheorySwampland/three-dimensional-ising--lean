module

public import UniqueCFT.Conformal.ObservationBoundDensityLimit
public import UniqueCFT.Observation.CellBudget
public import UniqueCFT.Lattice.Observation.CellDecay

/-! Assemble the likelihood, replacement, moment and locality estimates
of one actual report. The spatial mixing estimates follow from the
critical lattice state and the alignment of the microscopic sampler. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Tiling Tiling.MaskedContrast

/-- The constants in a table, using the physical mixing coefficient J
and separation b. They are independent of the observation window. -/
def gridConstant (B A P q b J : ℝ) (hb : 2 ≤ b) (hJ : 0 < J) : GridConstant where
  likelihood := B
  contrast := A
  ball := P
  mixing := spatialCost q b J
  separation := 2 * b
  mixing_nonneg := by
    have : 0 < b := by linarith
    unfold spatialCost
    positivity
  separation_ge := by linarith

namespace AlignedGrid.Report

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (e : G.Report)

/-- The data still required of one aligned report. The density of each
sign and its limiting expectation have already been identified. The
remaining moment bounds are taken on the common spin and noise space. -/
structure Estimates (B A P b : ℝ) where
  logs : e.Logs
  outside : ∀ n, Position → ℝ → e.Sample n → ℝ
  model : e.FullModel logs
  plus : e.LogControl 1 B
  minus : e.LogControl 2 B
  replacement : LimReplacement s atTop e.sampleMeasure
    (fun n => (logs n).contrast (timeParameter s.h)) B
  moment : LimGridMoment s atTop e.sampleMeasure (fun n => (logs n).contrast (timeParameter s.h))
    (fun n => e.readout n ∘ e.observation n 0) outside A P
  locality : ∀ᶠ n in atTop, ((logs n).contrast (timeParameter s.h)).Locality s (G.sampler n)
    (e.noiseMeasure n) (e.readout n ∘ e.observation n 0) (outside n) (2 * b)

variable {e} {B A P b J : ℝ} {K : CorrelationKernel}

/-- Derive the actual mixing estimate at every sufficiently fine mesh and
assemble the finite likelihood witness used in the observation inequality. -/
def Estimates.gridWitness (d : e.Estimates B A P b)
    (hK : RepresentsSeparatedMoments μ K)
    (hmix : PhysicalMixing ν (fun n => (G.m n : ℝ)⁻¹) s.q b J)
    (hlarge : b < s.L) (hthin : 2 * b * s.ratio < 1) :
    GridWitness s (gridConstant B A P s.q b J hmix.separation hmix.coeff)
      (observationAttenuation Δ (testVariance f) s.N * cosineVariation Δ μ f s.h) where
  N := G.N
  M := G.M
  K := G.K
  mesh := G.mesh
  width := G.width
  radius := G.radius
  ι := ℕ
  l := atTop
  Ω := e.Sample
  X n := (e.family n).span
  μ := e.sampleMeasure
  D n := (d.logs n).contrast (timeParameter s.h)
  Γ n := stdGaussian (e.family n).span
  u n := e.density n 0
  v n := e.density n 1
  w n := e.density n 2
  f := e.readout
  Y n := e.observation n 0
  G := d.outside
  density := e.limDensity hK d.model d.plus d.minus
  replacement := d.replacement
  moment := d.moment
  mixing := hmix.grid_limit (m := id) (U := G.sampler) (γ := e.noiseMeasure)
    G.mesh G.width G.radius hlarge hthin tendsto_id d.replacement d.moment d.locality

end AlignedGrid.Report
end UniqueCFT.Observation.Spin
end
