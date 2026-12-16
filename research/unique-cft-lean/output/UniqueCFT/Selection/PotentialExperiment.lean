module

public import UniqueCFT.Selection.PotentialLaw
public import UniqueCFT.Geometry.LoopReading

/-! The measured physical half-potential is the expectation in the
loop experiment. Its joint integrability follows from the loop test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter UniqueCFT.Geometry
open scoped Topology

variable {φ : ℝ → ℝ} {χ : ℝ × ℝ → ℝ} {a b B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {β : Ω → ℝ} {U : ℝ × ℝ → ℝ → ℝ}

/-- The raw reading in the angular table and the measured half-potential
are required to agree only on the support of the physical experiment. -/
theorem PhysicalDensity.loop_integral (h : PhysicalDensity φ χ a b B) {t η : ℝ}
    {p : ((ℝ × ℝ) × ℝ) × Ω → LoopMeasurement} {q : LoopReading}
    (hp : LoopTest (physicalLaw a b φ χ t μ) (fun z => (p z).read) q)
    (hr : ∀ᵐ z ∂physicalLaw a b φ χ t μ, (p z).read.potential / 2 =
      U (logRadii z.1) (η * β z.2)) :
    (∫ z, ((p z).bR + (p z).bx) / 2 +
      Real.pi * ((p z).R + 2 * (p z).r + (p z).R) * (p z).outer
        ∂physicalLaw a b φ χ t μ) = radiusTest a b φ χ (physicalAngle μ β U η) t := by
  have hi := (hp.potential.integrable.div_const 2).congr hr
  refine Eq.trans ?_ (h.integral hi)
  apply integral_congr_ae
  filter_upwards [hr] with z hz
  exact (p z).half_potential.symm.trans hz

/-- Convert the conclusion of `ApertureControl.angular_test` directly
to the final field of a `LoopExperiment`. -/
theorem PhysicalDensity.loop_test (h : PhysicalDensity φ χ a b B)
    {ι : Type*} {l : Filter ι} {t η M : ι → ℝ}
    {p : ι → ((ℝ × ℝ) × ℝ) × Ω → LoopMeasurement} {q : ι → LoopReading}
    (hp : ∀ᶠ i in l, LoopTest (physicalLaw a b φ χ (t i) μ) (fun z => (p i z).read) (q i))
    (hr : ∀ᶠ i in l, ∀ᵐ z ∂physicalLaw a b φ χ (t i) μ,
      (p i z).read.potential / 2 = U (logRadii z.1) (η i * β z.2))
    (ht : Tendsto (fun i => radiusTest a b φ χ (physicalAngle μ β U (η i)) (t i) - M i)
      l (𝓝 0)) :
    Tendsto (fun i => (∫ z, ((p i z).bR + (p i z).bx) / 2 +
      Real.pi * ((p i z).R + 2 * (p i z).r + (p i z).R) * (p i z).outer
        ∂physicalLaw a b φ χ (t i) μ) - M i) l (𝓝 0) := by
  refine ht.congr' ?_
  filter_upwards [hp, hr] with i hi hi'
  rw [h.loop_integral hi hi']

end UniqueCFT.Selection
end
