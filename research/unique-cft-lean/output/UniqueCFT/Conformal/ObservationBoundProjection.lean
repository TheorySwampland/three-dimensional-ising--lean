module

public import UniqueCFT.Observation.FiniteDifference.Report
public import UniqueCFT.Conformal.ObservationBoundSpin

/-! The finite marginal used by the Gaussian mixture is exactly the law
of the restriction of the critical infinite-volume spin sample. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory QFTModel.Ising3D

theorem finiteLaw_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : X → ℝ) (x : X) :
    finiteLaw p {x} = ENNReal.ofReal (p x) := by
  classical
  simp [finiteLaw, Set.indicator]

namespace Spin

/-- Restrict an infinite spin sample to the given observation sites. -/
def pattern (S : Finset Site) (σ : SpinConfiguration) : Pattern S := fun x => σ x.val

theorem measurable_pattern (S : Finset Site) : Measurable (pattern S) :=
  Measurable.of_eval fun x : ↥S => measurable_pi_apply x.val

theorem measurePreserving_pattern (ν : CriticalState) (S : Finset Site) :
    MeasurePreserving (pattern S) ν.val.toMeasure (finiteLaw (mass ν S)) := by
  refine ⟨measurable_pattern S, Measure.ext_of_singleton fun ρ => ?_⟩
  rw [Measure.map_apply (measurable_pattern S) (measurableSet_singleton _), finiteLaw_singleton,
    mass, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  ext σ
  exact funext_iff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Read the physical lattice signal on a finite set and add an
independent standard Gaussian, possibly obtained by projecting a larger
noise sample. -/
theorem measurePreserving_report_of_noise {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [SFinite μ] (ν : CriticalState) (S : Finset Site) (v : ↥S → E) {Z : Y → E}
    (hZ : MeasurePreserving Z μ (stdGaussian E)) :
    MeasurePreserving (fun x : SpinConfiguration × Y =>
      Signal.linear v value (pattern S x.1) + Z x.2) (ν.val.toMeasure.prod μ)
      (densityMeasure (stdGaussian E) (Mixture.density (mass ν S) (Signal.linear v value))) :=
  (Mixture.measurePreserving_report (mass ν S) (Signal.linear v value)
    (mass_nonneg ν S)).comp ((measurePreserving_pattern ν S).prod hZ)

/-- The canonical spin-noise observation has the exact likelihood
density used in the characteristic quotient. -/
theorem measurePreserving_report (ν : CriticalState) (S : Finset Site) (v : ↥S → E) :
    MeasurePreserving (fun x : SpinConfiguration × E =>
      Signal.linear v value (pattern S x.1) + x.2) (ν.val.toMeasure.prod (stdGaussian E))
      (densityMeasure (stdGaussian E) (Mixture.density (mass ν S) (Signal.linear v value))) :=
  measurePreserving_report_of_noise ν S v (MeasurePreserving.id _)

end Spin
end UniqueCFT.Observation
end
